#!/usr/bin/env pwsh
# ==========================================================================================
# CoreX Bounded Command Runner (`scripts/run_bounded.ps1`)
# ------------------------------------------------------------------------------------------
# Executes an external build, test, benchmark, linter, or fuzzing command under a strict
# wall-clock deadline. Streams stdout/stderr live without pipe-buffer deadlocks, closes
# stdin immediately so child tools cannot hang on interactive prompts, and terminates the
# entire child process tree (`Process.Kill(entireProcessTree: true)` + Windows `taskkill`)
# with exit code `124` if the deadline expires.
#
# Usage:
#   pwsh -NoProfile -File scripts/run_bounded.ps1 -TimeoutSec 180 -- zig build test-fast
#   pwsh -NoProfile -File scripts/run_bounded.ps1 --timeout-sec=180 -- corex check core/lib.cx
# ==========================================================================================

Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'

# -------------------------------------- INTERNALS -----------------------------------------

function Write-UsageError {
    param([string]$Message)
    [Console]::Error.WriteLine("[corex-runner] ✗ $Message")
    [Console]::Error.WriteLine("Usage: pwsh -NoProfile -File scripts/run_bounded.ps1 -TimeoutSec <seconds> [--] <command> [args…]")
    exit 2
}

function Stop-ProcessTree {
    param([System.Diagnostics.Process]$TargetProcess)
    $targetPid = $TargetProcess.Id
    if ($IsWindows) {
        try {
            & taskkill.exe /PID $targetPid /T /F 2>$null | Out-Null
        } catch {
            # Ignore if process already exited before `taskkill` attached.
        }
    }
    try {
        if (-not $TargetProcess.HasExited) {
            $TargetProcess.Kill($true)
        }
    } catch {
        # Ignore race when process exits concurrently during tree teardown.
    }
}

# ----------------------------------------- MAIN -------------------------------------------

$timeoutSec = 0
$argIndex = 0
$totalArgs = $args.Count

while ($argIndex -lt $totalArgs) {
    $token = [string]$args[$argIndex]
    if ($token -eq '--') {
        $argIndex += 1
        break
    } elseif (($token -eq '-TimeoutSec') -or ($token -eq '--timeout-sec') -or ($token -eq '-t')) {
        if (($argIndex + 1) -ge $totalArgs) {
            Write-UsageError "Missing integer value after '$token'."
        }
        $parsedTimeout = 0
        if (-not [int]::TryParse([string]$args[$argIndex + 1], [ref]$parsedTimeout) -or ($parsedTimeout -le 0)) {
            Write-UsageError "Invalid timeout '$($args[$argIndex + 1])'; expected positive integer seconds."
        }
        $timeoutSec = $parsedTimeout
        $argIndex += 2
    } elseif ($token.StartsWith('--timeout-sec=')) {
        $rawValue = $token.Substring('--timeout-sec='.Length)
        $parsedTimeout = 0
        if (-not [int]::TryParse($rawValue, [ref]$parsedTimeout) -or ($parsedTimeout -le 0)) {
            Write-UsageError "Invalid timeout '$rawValue'; expected positive integer seconds."
        }
        $timeoutSec = $parsedTimeout
        $argIndex += 1
    } else {
        break
    }
}

if ($timeoutSec -le 0) {
    Write-UsageError "Mandatory -TimeoutSec <seconds> (or --timeout-sec=<seconds>) was not provided."
}
if ($argIndex -ge $totalArgs) {
    Write-UsageError "No target command specified."
}

$exeName = [string]$args[$argIndex]
$commandTail = @()
for ($i = $argIndex + 1; $i -lt $totalArgs; $i += 1) {
    $commandTail += [string]$args[$i]
}

$resolvedCommand = Get-Command -Name $exeName -ErrorAction SilentlyContinue | Select-Object -First 1
$resolvedPath = if ($null -ne $resolvedCommand -and $resolvedCommand.Path) {
    $resolvedCommand.Path
} else {
    $exeName
}

$startInfo = [System.Diagnostics.ProcessStartInfo]::new()
$startInfo.WorkingDirectory = (Get-Location).ProviderPath
$startInfo.UseShellExecute = $false
$startInfo.RedirectStandardInput = $true
$startInfo.RedirectStandardOutput = $false
$startInfo.RedirectStandardError = $false

if ($resolvedPath.EndsWith('.ps1', [System.StringComparison]::OrdinalIgnoreCase)) {
    $pwshBinary = (Get-Process -Id $PID).MainModule.FileName
    $startInfo.FileName = $pwshBinary
    $startInfo.ArgumentList.Add('-NoProfile')
    $startInfo.ArgumentList.Add('-File')
    $startInfo.ArgumentList.Add($resolvedPath)
    foreach ($item in $commandTail) {
        $startInfo.ArgumentList.Add($item)
    }
} elseif ($IsWindows -and ($resolvedPath.EndsWith('.cmd', [System.StringComparison]::OrdinalIgnoreCase) -or $resolvedPath.EndsWith('.bat', [System.StringComparison]::OrdinalIgnoreCase))) {
    $comSpec = if ($env:ComSpec) { $env:ComSpec } else { 'cmd.exe' }
    $startInfo.FileName = $comSpec
    $startInfo.ArgumentList.Add('/d')
    $startInfo.ArgumentList.Add('/c')
    $startInfo.ArgumentList.Add($resolvedPath)
    foreach ($item in $commandTail) {
        $startInfo.ArgumentList.Add($item)
    }
} else {
    $startInfo.FileName = $resolvedPath
    foreach ($item in $commandTail) {
        $startInfo.ArgumentList.Add($item)
    }
}

$stopwatch = [System.Diagnostics.Stopwatch]::StartNew()
$childProcess = [System.Diagnostics.Process]::new()
$childProcess.StartInfo = $startInfo

try {
    if (-not $childProcess.Start()) {
        [Console]::Error.WriteLine("[corex-runner] ✗ Failed to start command '$exeName'.")
        exit 127
    }
} catch {
    [Console]::Error.WriteLine("[corex-runner] ✗ Failed to launch '$exeName': $($_.Exception.Message)")
    exit 127
}

# Close stdin immediately so no non-interactive task can block awaiting console input:
try {
    $childProcess.StandardInput.Close()
} catch {
    # Ignore if child closed stdin immediately on startup.
}

$timeoutMs = [int64]$timeoutSec * 1000
if ($timeoutMs -gt [int]::MaxValue) {
    $timeoutMs = [int]::MaxValue
}

$finishedInTime = $childProcess.WaitForExit([int]$timeoutMs)
if (-not $finishedInTime) {
    $killedPid = $childProcess.Id
    Stop-ProcessTree -TargetProcess $childProcess
    try {
        $null = $childProcess.WaitForExit(3000)
    } catch {
        # Ignore post-kill wait errors.
    }
    $stopwatch.Stop()
    $elapsedSec = [Math]::Round($stopwatch.Elapsed.TotalSeconds, 2)
    $renderedCmd = (@($exeName) + $commandTail) -join ' '
    [Console]::Error.WriteLine("[corex-runner] ✗ TIMEOUT after $($elapsedSec)s (limit: $($timeoutSec)s) – killed process tree (PID $killedPid): $renderedCmd")
    $childProcess.Dispose()
    exit 124
}

# Flush remaining child exit state before reading ExitCode:
$childProcess.WaitForExit()
$exitCode = $childProcess.ExitCode
$childProcess.Dispose()
exit $exitCode
