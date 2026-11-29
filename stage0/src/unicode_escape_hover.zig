//! Unicode & Hex Escape Hover Inspector for `corex lsp`
//!
//! Scans cooked string, format-string, character, and byte literals left-to-right without
//! backtracking to resolve `\u{…}` and `\x…` escape sequences under the cursor into rich,
//! zero-network-latency CommonMark/HTML hover cards (`sans` & `mono` previews, space width
//! framing, combining-mark `◌` carriers, safe control pictures, `W0102`/`UTS #39` warnings,
//! official Unicode 16.0 names/blocks, codepoint notations, and UTF-8 byte encodings).

const std = @import("std");
const mem_foundation = @import("mem_foundation.zig");
const syntax_arenas = @import("syntax_arenas.zig");
const unicode_confusables = @import("unicode_confusables.zig");

const FileId = mem_foundation.FileId;
const Span = mem_foundation.Span;
const TokenKind = syntax_arenas.TokenKind;
const ScriptTag = unicode_confusables.ScriptTag;

// ---------------------------------------- TYPES ----------------------------------------

/// Resolved hover card span and CommonMark payload for a `\u{…}` or `\x…` escape sequence.
pub const EscapeHoverCard = struct {
    /// Exact byte span `[esc_start, esc_end)` of the `\u{…}` or `\x…` escape sequence.
    span: Span,
    /// CommonMark + safe inline HTML (`<b>`, `<i>`, `<code>`, `<sub>`) hover body.
    markdown: []const u8,
};

/// Sorted `(codepoint, official_name)` entry for curated Unicode 16.0 scalar names.
const NamedScalarEntry = struct {
    /// Unicode scalar value (`U+0080..U+10FFFF`).
    cp: u21,
    /// Official uppercase Unicode 16.0 character name.
    name: []const u8,
};

/// Contiguous `[lo, hi]` Unicode 16.0 block range entry sorted by `lo` ascending.
const UnicodeBlockEntry = struct {
    /// Inclusive block start codepoint.
    lo: u21,
    /// Inclusive block end codepoint.
    hi: u21,
    /// Official Unicode 16.0 block name.
    block_name: []const u8,
};

/// Control or invisible format character mnemonic (`abbr`) and human-readable label.
const ControlSpec = struct {
    /// Short ISO 6429 / Unicode alias (`NUL`, `ESC`, `ZWSP`, `RLO`, …).
    abbr: []const u8,
    /// Title-cased display description.
    label: []const u8,
    /// Official uppercase Unicode / ISO 6429 name.
    official: []const u8,
};

// --------------------------------------- CONSTS ----------------------------------------

/// Exact ISO 6429 C0 control metadata (`U+0000..U+001F`).
const C0_CONTROL_TABLE = [32]ControlSpec{
    .{ .abbr = "NUL", .label = "Null", .official = "NULL" },
    .{ .abbr = "SOH", .label = "Start of Heading", .official = "START OF HEADING" },
    .{ .abbr = "STX", .label = "Start of Text", .official = "START OF TEXT" },
    .{ .abbr = "ETX", .label = "End of Text", .official = "END OF TEXT" },
    .{ .abbr = "EOT", .label = "End of Transmission", .official = "END OF TRANSMISSION" },
    .{ .abbr = "ENQ", .label = "Enquiry", .official = "ENQUIRY" },
    .{ .abbr = "ACK", .label = "Acknowledge", .official = "ACKNOWLEDGE" },
    .{ .abbr = "BEL", .label = "Bell", .official = "BELL" },
    .{ .abbr = "BS", .label = "Backspace", .official = "BACKSPACE" },
    .{ .abbr = "HT", .label = "Horizontal Tab", .official = "CHARACTER TABULATION" },
    .{ .abbr = "LF", .label = "Line Feed", .official = "LINE FEED" },
    .{ .abbr = "VT", .label = "Vertical Tab", .official = "LINE TABULATION" },
    .{ .abbr = "FF", .label = "Form Feed", .official = "FORM FEED" },
    .{ .abbr = "CR", .label = "Carriage Return", .official = "CARRIAGE RETURN" },
    .{ .abbr = "SO", .label = "Shift Out", .official = "SHIFT OUT" },
    .{ .abbr = "SI", .label = "Shift In", .official = "SHIFT IN" },
    .{ .abbr = "DLE", .label = "Data Link Escape", .official = "DATA LINK ESCAPE" },
    .{ .abbr = "DC1", .label = "Device Control 1", .official = "DEVICE CONTROL ONE" },
    .{ .abbr = "DC2", .label = "Device Control 2", .official = "DEVICE CONTROL TWO" },
    .{ .abbr = "DC3", .label = "Device Control 3", .official = "DEVICE CONTROL THREE" },
    .{ .abbr = "DC4", .label = "Device Control 4", .official = "DEVICE CONTROL FOUR" },
    .{ .abbr = "NAK", .label = "Negative Acknowledge", .official = "NEGATIVE ACKNOWLEDGE" },
    .{ .abbr = "SYN", .label = "Synchronous Idle", .official = "SYNCHRONOUS IDLE" },
    .{ .abbr = "ETB", .label = "End of Transmission Block", .official = "END OF TRANSMISSION BLOCK" },
    .{ .abbr = "CAN", .label = "Cancel", .official = "CANCEL" },
    .{ .abbr = "EM", .label = "End of Medium", .official = "END OF MEDIUM" },
    .{ .abbr = "SUB", .label = "Substitute", .official = "SUBSTITUTE" },
    .{ .abbr = "ESC", .label = "Escape", .official = "ESCAPE" },
    .{ .abbr = "FS", .label = "File Separator", .official = "INFORMATION SEPARATOR FOUR" },
    .{ .abbr = "GS", .label = "Group Separator", .official = "INFORMATION SEPARATOR THREE" },
    .{ .abbr = "RS", .label = "Record Separator", .official = "INFORMATION SEPARATOR TWO" },
    .{ .abbr = "US", .label = "Unit Separator", .official = "INFORMATION SEPARATOR ONE" },
};

/// Official Unicode names for ASCII digits `0..9`.
const ASCII_DIGIT_NAMES = [10][]const u8{
    "DIGIT ZERO",
    "DIGIT ONE",
    "DIGIT TWO",
    "DIGIT THREE",
    "DIGIT FOUR",
    "DIGIT FIVE",
    "DIGIT SIX",
    "DIGIT SEVEN",
    "DIGIT EIGHT",
    "DIGIT NINE",
};

/// Official Greek letter base names (`U+0391..U+03A9` / `U+03B1..U+03C9`, slot `17` unused/`FINAL SIGMA`).
const GREEK_BASE_NAMES = [25][]const u8{
    "ALPHA",
    "BETA",
    "GAMMA",
    "DELTA",
    "EPSILON",
    "ZETA",
    "ETA",
    "THETA",
    "IOTA",
    "KAPPA",
    "LAMDA",
    "MU",
    "NU",
    "XI",
    "OMICRON",
    "PI",
    "RHO",
    "FINAL SIGMA",
    "SIGMA",
    "TAU",
    "UPSILON",
    "PHI",
    "CHI",
    "PSI",
    "OMEGA",
};

/// Hangul Jamo `L` (`Choseong`) short names per Unicode Standard §4.8 (`19` entries).
const HANGUL_JAMO_L = [19][]const u8{
    "G",  "GG", "N", "D",  "DD", "R", "M", "B", "BB", "S",
    "SS", "",   "J", "JJ", "C",  "K", "T", "P", "H",
};

/// Hangul Jamo `V` (`Jungseong`) short names per Unicode Standard §4.8 (`21` entries).
const HANGUL_JAMO_V = [21][]const u8{
    "A",  "AE", "YA", "YAE", "EO", "E",  "YEO", "YE", "O",  "WA", "WAE",
    "OE", "YO", "U",  "WEO", "WE", "WI", "YU",  "EU", "YI", "I",
};

/// Hangul Jamo `T` (`Jongseong`) short names per Unicode Standard §4.8 (`28` entries).
const HANGUL_JAMO_T = [28][]const u8{
    "",   "G",  "GG", "GS", "N",  "NJ", "NH", "D",  "L", "LG", "LM", "LB", "LS", "LT",
    "LP", "LH", "M",  "B",  "BS", "S",  "SS", "NG", "J", "C",  "K",  "T",  "P",  "H",
};

/// Sorted curated table of common non-ASCII Unicode 16.0 character names (`O(log N)` binary search).
const CURATED_SCALAR_NAMES = [_]NamedScalarEntry{
    .{ .cp = 0x00A0, .name = "NO-BREAK SPACE" },
    .{ .cp = 0x00A1, .name = "INVERTED EXCLAMATION MARK" },
    .{ .cp = 0x00A2, .name = "CENT SIGN" },
    .{ .cp = 0x00A3, .name = "POUND SIGN" },
    .{ .cp = 0x00A4, .name = "CURRENCY SIGN" },
    .{ .cp = 0x00A5, .name = "YEN SIGN" },
    .{ .cp = 0x00A6, .name = "BROKEN BAR" },
    .{ .cp = 0x00A7, .name = "SECTION SIGN" },
    .{ .cp = 0x00A9, .name = "COPYRIGHT SIGN" },
    .{ .cp = 0x00AB, .name = "LEFT-POINTING DOUBLE ANGLE QUOTATION MARK" },
    .{ .cp = 0x00AC, .name = "NOT SIGN" },
    .{ .cp = 0x00AD, .name = "SOFT HYPHEN" },
    .{ .cp = 0x00AE, .name = "REGISTERED SIGN" },
    .{ .cp = 0x00B0, .name = "DEGREE SIGN" },
    .{ .cp = 0x00B1, .name = "PLUS-MINUS SIGN" },
    .{ .cp = 0x00B2, .name = "SUPERSCRIPT TWO" },
    .{ .cp = 0x00B3, .name = "SUPERSCRIPT THREE" },
    .{ .cp = 0x00B5, .name = "MICRO SIGN" },
    .{ .cp = 0x00B6, .name = "PILCROW SIGN" },
    .{ .cp = 0x00B7, .name = "MIDDLE DOT" },
    .{ .cp = 0x00B9, .name = "SUPERSCRIPT ONE" },
    .{ .cp = 0x00BB, .name = "RIGHT-POINTING DOUBLE ANGLE QUOTATION MARK" },
    .{ .cp = 0x00BC, .name = "VULGAR FRACTION ONE QUARTER" },
    .{ .cp = 0x00BD, .name = "VULGAR FRACTION ONE HALF" },
    .{ .cp = 0x00BE, .name = "VULGAR FRACTION THREE QUARTERS" },
    .{ .cp = 0x00BF, .name = "INVERTED QUESTION MARK" },
    .{ .cp = 0x00D7, .name = "MULTIPLICATION SIGN" },
    .{ .cp = 0x00DF, .name = "LATIN SMALL LETTER SHARP S" },
    .{ .cp = 0x00E4, .name = "LATIN SMALL LETTER A WITH DIAERESIS" },
    .{ .cp = 0x00E9, .name = "LATIN SMALL LETTER E WITH ACUTE" },
    .{ .cp = 0x00F6, .name = "LATIN SMALL LETTER O WITH DIAERESIS" },
    .{ .cp = 0x00F7, .name = "DIVISION SIGN" },
    .{ .cp = 0x00FC, .name = "LATIN SMALL LETTER U WITH DIAERESIS" },
    .{ .cp = 0x0300, .name = "COMBINING GRAVE ACCENT" },
    .{ .cp = 0x0301, .name = "COMBINING ACUTE ACCENT" },
    .{ .cp = 0x0302, .name = "COMBINING CIRCUMFLEX ACCENT" },
    .{ .cp = 0x0303, .name = "COMBINING TILDE" },
    .{ .cp = 0x0304, .name = "COMBINING MACRON" },
    .{ .cp = 0x0308, .name = "COMBINING DIAERESIS" },
    .{ .cp = 0x030A, .name = "COMBINING RING ABOVE" },
    .{ .cp = 0x0327, .name = "COMBINING CEDILLA" },
    .{ .cp = 0x0410, .name = "CYRILLIC CAPITAL LETTER A" },
    .{ .cp = 0x0430, .name = "CYRILLIC SMALL LETTER A" },
    .{ .cp = 0x0435, .name = "CYRILLIC SMALL LETTER IE" },
    .{ .cp = 0x043E, .name = "CYRILLIC SMALL LETTER O" },
    .{ .cp = 0x0440, .name = "CYRILLIC SMALL LETTER ER" },
    .{ .cp = 0x0441, .name = "CYRILLIC SMALL LETTER ES" },
    .{ .cp = 0x0445, .name = "CYRILLIC SMALL LETTER HA" },
    .{ .cp = 0x061C, .name = "ARABIC LETTER MARK" },
    .{ .cp = 0x1680, .name = "OGHAM SPACE MARK" },
    .{ .cp = 0x2000, .name = "EN QUAD" },
    .{ .cp = 0x2001, .name = "EM QUAD" },
    .{ .cp = 0x2002, .name = "EN SPACE" },
    .{ .cp = 0x2003, .name = "EM SPACE" },
    .{ .cp = 0x2004, .name = "THREE-PER-EM SPACE" },
    .{ .cp = 0x2005, .name = "FOUR-PER-EM SPACE" },
    .{ .cp = 0x2006, .name = "SIX-PER-EM SPACE" },
    .{ .cp = 0x2007, .name = "FIGURE SPACE" },
    .{ .cp = 0x2008, .name = "PUNCTUATION SPACE" },
    .{ .cp = 0x2009, .name = "THIN SPACE" },
    .{ .cp = 0x200A, .name = "HAIR SPACE" },
    .{ .cp = 0x200B, .name = "ZERO WIDTH SPACE" },
    .{ .cp = 0x200C, .name = "ZERO WIDTH NON-JOINER" },
    .{ .cp = 0x200D, .name = "ZERO WIDTH JOINER" },
    .{ .cp = 0x200E, .name = "LEFT-TO-RIGHT MARK" },
    .{ .cp = 0x200F, .name = "RIGHT-TO-LEFT MARK" },
    .{ .cp = 0x2010, .name = "HYPHEN" },
    .{ .cp = 0x2011, .name = "NON-BREAKING HYPHEN" },
    .{ .cp = 0x2012, .name = "FIGURE DASH" },
    .{ .cp = 0x2013, .name = "EN DASH" },
    .{ .cp = 0x2014, .name = "EM DASH" },
    .{ .cp = 0x2018, .name = "LEFT SINGLE QUOTATION MARK" },
    .{ .cp = 0x2019, .name = "RIGHT SINGLE QUOTATION MARK" },
    .{ .cp = 0x201C, .name = "LEFT DOUBLE QUOTATION MARK" },
    .{ .cp = 0x201D, .name = "RIGHT DOUBLE QUOTATION MARK" },
    .{ .cp = 0x2020, .name = "DAGGER" },
    .{ .cp = 0x2021, .name = "DOUBLE DAGGER" },
    .{ .cp = 0x2022, .name = "BULLET" },
    .{ .cp = 0x2026, .name = "HORIZONTAL ELLIPSIS" },
    .{ .cp = 0x2028, .name = "LINE SEPARATOR" },
    .{ .cp = 0x2029, .name = "PARAGRAPH SEPARATOR" },
    .{ .cp = 0x202A, .name = "LEFT-TO-RIGHT EMBEDDING" },
    .{ .cp = 0x202B, .name = "RIGHT-TO-LEFT EMBEDDING" },
    .{ .cp = 0x202C, .name = "POP DIRECTIONAL FORMATTING" },
    .{ .cp = 0x202D, .name = "LEFT-TO-RIGHT OVERRIDE" },
    .{ .cp = 0x202E, .name = "RIGHT-TO-LEFT OVERRIDE" },
    .{ .cp = 0x202F, .name = "NARROW NO-BREAK SPACE" },
    .{ .cp = 0x2030, .name = "PER MILLE SIGN" },
    .{ .cp = 0x2032, .name = "PRIME" },
    .{ .cp = 0x2033, .name = "DOUBLE PRIME" },
    .{ .cp = 0x205F, .name = "MEDIUM MATHEMATICAL SPACE" },
    .{ .cp = 0x2060, .name = "WORD JOINER" },
    .{ .cp = 0x2066, .name = "LEFT-TO-RIGHT ISOLATE" },
    .{ .cp = 0x2067, .name = "RIGHT-TO-LEFT ISOLATE" },
    .{ .cp = 0x2068, .name = "FIRST STRONG ISOLATE" },
    .{ .cp = 0x2069, .name = "POP DIRECTIONAL ISOLATE" },
    .{ .cp = 0x20AC, .name = "EURO SIGN" },
    .{ .cp = 0x2122, .name = "TRADE MARK SIGN" },
    .{ .cp = 0x2190, .name = "LEFTWARDS ARROW" },
    .{ .cp = 0x2191, .name = "UPWARDS ARROW" },
    .{ .cp = 0x2192, .name = "RIGHTWARDS ARROW" },
    .{ .cp = 0x2193, .name = "DOWNWARDS ARROW" },
    .{ .cp = 0x2194, .name = "LEFT RIGHT ARROW" },
    .{ .cp = 0x21D2, .name = "RIGHTWARDS DOUBLE ARROW" },
    .{ .cp = 0x2200, .name = "FOR ALL" },
    .{ .cp = 0x2203, .name = "THERE EXISTS" },
    .{ .cp = 0x2205, .name = "EMPTY SET" },
    .{ .cp = 0x2208, .name = "ELEMENT OF" },
    .{ .cp = 0x2212, .name = "MINUS SIGN" },
    .{ .cp = 0x221A, .name = "SQUARE ROOT" },
    .{ .cp = 0x221E, .name = "INFINITY" },
    .{ .cp = 0x2227, .name = "LOGICAL AND" },
    .{ .cp = 0x2228, .name = "LOGICAL OR" },
    .{ .cp = 0x2229, .name = "INTERSECTION" },
    .{ .cp = 0x222A, .name = "UNION" },
    .{ .cp = 0x2248, .name = "ALMOST EQUAL TO" },
    .{ .cp = 0x2260, .name = "NOT EQUAL TO" },
    .{ .cp = 0x2261, .name = "IDENTICAL TO" },
    .{ .cp = 0x2264, .name = "LESS-THAN OR EQUAL TO" },
    .{ .cp = 0x2265, .name = "GREATER-THAN OR EQUAL TO" },
    .{ .cp = 0x2500, .name = "BOX DRAWINGS LIGHT HORIZONTAL" },
    .{ .cp = 0x2502, .name = "BOX DRAWINGS LIGHT VERTICAL" },
    .{ .cp = 0x250C, .name = "BOX DRAWINGS LIGHT DOWN AND RIGHT" },
    .{ .cp = 0x2510, .name = "BOX DRAWINGS LIGHT DOWN AND LEFT" },
    .{ .cp = 0x2514, .name = "BOX DRAWINGS LIGHT UP AND RIGHT" },
    .{ .cp = 0x2518, .name = "BOX DRAWINGS LIGHT UP AND LEFT" },
    .{ .cp = 0x251C, .name = "BOX DRAWINGS LIGHT VERTICAL AND RIGHT" },
    .{ .cp = 0x2524, .name = "BOX DRAWINGS LIGHT VERTICAL AND LEFT" },
    .{ .cp = 0x256D, .name = "BOX DRAWINGS LIGHT ARC DOWN AND RIGHT" },
    .{ .cp = 0x256E, .name = "BOX DRAWINGS LIGHT ARC DOWN AND LEFT" },
    .{ .cp = 0x256F, .name = "BOX DRAWINGS LIGHT ARC UP AND LEFT" },
    .{ .cp = 0x2570, .name = "BOX DRAWINGS LIGHT ARC UP AND RIGHT" },
    .{ .cp = 0x2588, .name = "FULL BLOCK" },
    .{ .cp = 0x258F, .name = "LEFT ONE EIGHTH BLOCK" },
    .{ .cp = 0x2595, .name = "RIGHT ONE EIGHTH BLOCK" },
    .{ .cp = 0x25B8, .name = "BLACK RIGHT-POINTING SMALL TRIANGLE" },
    .{ .cp = 0x25CC, .name = "DOTTED CIRCLE" },
    .{ .cp = 0x26A0, .name = "WARNING SIGN" },
    .{ .cp = 0x2713, .name = "CHECK MARK" },
    .{ .cp = 0x2714, .name = "HEAVY CHECK MARK" },
    .{ .cp = 0x2717, .name = "BALLOT X" },
    .{ .cp = 0x2718, .name = "HEAVY BALLOT X" },
    .{ .cp = 0x3000, .name = "IDEOGRAPHIC SPACE" },
    .{ .cp = 0xFEFF, .name = "ZERO WIDTH NO-BREAK SPACE" },
    .{ .cp = 0xFFFC, .name = "OBJECT REPLACEMENT CHARACTER" },
    .{ .cp = 0xFFFD, .name = "REPLACEMENT CHARACTER" },
};

/// Sorted major Unicode 16.0 block table (`O(log N)` binary search fallback).
const UNICODE_BLOCKS = [_]UnicodeBlockEntry{
    .{ .lo = 0x0000, .hi = 0x007F, .block_name = "Basic Latin" },
    .{ .lo = 0x0080, .hi = 0x00FF, .block_name = "Latin-1 Supplement" },
    .{ .lo = 0x0100, .hi = 0x017F, .block_name = "Latin Extended-A" },
    .{ .lo = 0x0180, .hi = 0x024F, .block_name = "Latin Extended-B" },
    .{ .lo = 0x0250, .hi = 0x02AF, .block_name = "IPA Extensions" },
    .{ .lo = 0x02B0, .hi = 0x02FF, .block_name = "Spacing Modifier Letters" },
    .{ .lo = 0x0300, .hi = 0x036F, .block_name = "Combining Diacritical Marks" },
    .{ .lo = 0x0370, .hi = 0x03FF, .block_name = "Greek and Coptic" },
    .{ .lo = 0x0400, .hi = 0x04FF, .block_name = "Cyrillic" },
    .{ .lo = 0x0500, .hi = 0x052F, .block_name = "Cyrillic Supplement" },
    .{ .lo = 0x0530, .hi = 0x058F, .block_name = "Armenian" },
    .{ .lo = 0x0590, .hi = 0x05FF, .block_name = "Hebrew" },
    .{ .lo = 0x0600, .hi = 0x06FF, .block_name = "Arabic" },
    .{ .lo = 0x0900, .hi = 0x097F, .block_name = "Devanagari" },
    .{ .lo = 0x0E00, .hi = 0x0E7F, .block_name = "Thai" },
    .{ .lo = 0x10A0, .hi = 0x10FF, .block_name = "Georgian" },
    .{ .lo = 0x1100, .hi = 0x11FF, .block_name = "Hangul Jamo" },
    .{ .lo = 0x13A0, .hi = 0x13FF, .block_name = "Cherokee" },
    .{ .lo = 0x1680, .hi = 0x169F, .block_name = "Ogham" },
    .{ .lo = 0x16A0, .hi = 0x16FF, .block_name = "Runic" },
    .{ .lo = 0x1E00, .hi = 0x1EFF, .block_name = "Latin Extended Additional" },
    .{ .lo = 0x1F00, .hi = 0x1FFF, .block_name = "Greek Extended" },
    .{ .lo = 0x2000, .hi = 0x206F, .block_name = "General Punctuation" },
    .{ .lo = 0x2070, .hi = 0x209F, .block_name = "Superscripts and Subscripts" },
    .{ .lo = 0x20A0, .hi = 0x20CF, .block_name = "Currency Symbols" },
    .{ .lo = 0x20D0, .hi = 0x20FF, .block_name = "Combining Diacritical Marks for Symbols" },
    .{ .lo = 0x2100, .hi = 0x214F, .block_name = "Letterlike Symbols" },
    .{ .lo = 0x2150, .hi = 0x218F, .block_name = "Number Forms" },
    .{ .lo = 0x2190, .hi = 0x21FF, .block_name = "Arrows" },
    .{ .lo = 0x2200, .hi = 0x22FF, .block_name = "Mathematical Operators" },
    .{ .lo = 0x2300, .hi = 0x23FF, .block_name = "Miscellaneous Technical" },
    .{ .lo = 0x2400, .hi = 0x243F, .block_name = "Control Pictures" },
    .{ .lo = 0x2460, .hi = 0x24FF, .block_name = "Enclosed Alphanumerics" },
    .{ .lo = 0x2500, .hi = 0x257F, .block_name = "Box Drawing" },
    .{ .lo = 0x2580, .hi = 0x259F, .block_name = "Block Elements" },
    .{ .lo = 0x25A0, .hi = 0x25FF, .block_name = "Geometric Shapes" },
    .{ .lo = 0x2600, .hi = 0x26FF, .block_name = "Miscellaneous Symbols" },
    .{ .lo = 0x2700, .hi = 0x27BF, .block_name = "Dingbats" },
    .{ .lo = 0x27C0, .hi = 0x27EF, .block_name = "Miscellaneous Mathematical Symbols-A" },
    .{ .lo = 0x27F0, .hi = 0x27FF, .block_name = "Supplemental Arrows-A" },
    .{ .lo = 0x2800, .hi = 0x28FF, .block_name = "Braille Patterns" },
    .{ .lo = 0x2900, .hi = 0x297F, .block_name = "Supplemental Arrows-B" },
    .{ .lo = 0x2980, .hi = 0x29FF, .block_name = "Miscellaneous Mathematical Symbols-B" },
    .{ .lo = 0x2A00, .hi = 0x2AFF, .block_name = "Supplemental Mathematical Operators" },
    .{ .lo = 0x3000, .hi = 0x303F, .block_name = "CJK Symbols and Punctuation" },
    .{ .lo = 0x3040, .hi = 0x309F, .block_name = "Hiragana" },
    .{ .lo = 0x30A0, .hi = 0x30FF, .block_name = "Katakana" },
    .{ .lo = 0x3400, .hi = 0x4DBF, .block_name = "CJK Unified Ideographs Extension A" },
    .{ .lo = 0x4E00, .hi = 0x9FFF, .block_name = "CJK Unified Ideographs" },
    .{ .lo = 0xAC00, .hi = 0xD7AF, .block_name = "Hangul Syllables" },
    .{ .lo = 0xE000, .hi = 0xF8FF, .block_name = "Private Use Area" },
    .{ .lo = 0xFE00, .hi = 0xFE0F, .block_name = "Variation Selectors" },
    .{ .lo = 0xFE20, .hi = 0xFE2F, .block_name = "Combining Half Marks" },
    .{ .lo = 0xFE70, .hi = 0xFEFF, .block_name = "Arabic Presentation Forms-B" },
    .{ .lo = 0xFF00, .hi = 0xFFEF, .block_name = "Halfwidth and Fullwidth Forms" },
    .{ .lo = 0xFFF0, .hi = 0xFFFF, .block_name = "Specials" },
    .{ .lo = 0x10330, .hi = 0x1034F, .block_name = "Gothic" },
    .{ .lo = 0x1D400, .hi = 0x1D7FF, .block_name = "Mathematical Alphanumeric Symbols" },
    .{ .lo = 0x1F000, .hi = 0x1FAFF, .block_name = "Supplementary Pictographic Symbols" },
    .{ .lo = 0x20000, .hi = 0x2A6DF, .block_name = "CJK Unified Ideographs Extension B" },
    .{ .lo = 0xE0000, .hi = 0xE007F, .block_name = "Tags" },
    .{ .lo = 0xE0100, .hi = 0xE01EF, .block_name = "Variation Selectors Supplement" },
    .{ .lo = 0xF0000, .hi = 0x10FFFF, .block_name = "Supplementary Private Use Area" },
};

// -------------------------------------- INTERNALS --------------------------------------

/// Returns `true` when `byte_val` is an ASCII hexadecimal digit (`0-9`, `a-f`, `A-F`).
inline fn isHexByte(byte_val: u8) bool {
    return std.ascii.isHex(byte_val);
}

/// Parses an uppercase/lowercase hexadecimal slice into a `u32`, returning `null` on overflow or non-hex bytes.
fn parseHexSliceU32(hex_bytes: []const u8) ?u32 {
    if (hex_bytes.len == 0 or hex_bytes.len > 8) return null;
    var acc: u32 = 0;
    for (hex_bytes) |ch_val| {
        const digit: u32 = switch (ch_val) {
            '0'...'9' => ch_val - '0',
            'a'...'f' => ch_val - 'a' + 10,
            'A'...'F' => ch_val - 'A' + 10,
            else => return null,
        };
        acc = (acc << 4) | digit;
    }
    return acc;
}

/// Skips past an `{expr}` interpolation hole starting at `{` inside `source[open_idx..body_end)`.
fn skipFmtHole(source: []const u8, open_idx: usize, body_end: usize) usize {
    var cur = open_idx + 1;
    var depth: u32 = 1;
    while (cur < body_end and depth > 0) {
        const byte_val = source[cur];
        if (byte_val == '"' or byte_val == '\'') {
            const quote = byte_val;
            cur += 1;
            while (cur < body_end and source[cur] != quote) {
                if (source[cur] == '\\' and cur + 1 < body_end) {
                    cur += 2;
                } else {
                    cur += 1;
                }
            }
            if (cur < body_end) cur += 1;
            continue;
        }
        if (byte_val == '{') {
            depth += 1;
        } else if (byte_val == '}') {
            depth -= 1;
        }
        cur += 1;
    }
    return cur;
}

/// Returns `true` when `cp` is a visible or fixed-width Unicode space scalar.
fn isSpaceScalar(cp: u21) bool {
    return cp == 0x0020 or cp == 0x00A0 or cp == 0x1680 or
        (cp >= 0x2000 and cp <= 0x200A) or
        cp == 0x202F or cp == 0x205F or cp == 0x3000;
}

/// Returns `true` when `cp` is a non-spacing/enclosing combining mark rendered on `◌` (`U+25CC`).
fn isCombiningMarkScalar(cp: u21) bool {
    return (cp >= 0x0300 and cp <= 0x036F) or
        (cp >= 0x0483 and cp <= 0x0489) or
        (cp >= 0x0591 and cp <= 0x05BD) or
        (cp >= 0x064B and cp <= 0x065F) or
        (cp >= 0x1AB0 and cp <= 0x1AFF) or
        (cp >= 0x1DC0 and cp <= 0x1DFF) or
        (cp >= 0x20D0 and cp <= 0x20FF) or
        (cp >= 0xFE20 and cp <= 0xFE2F);
}

/// Resolves control/invisible format characters (`C0`, `DEL`, `C1`, bidi, zero-width, variation selectors).
fn lookupControlOrInvisible(cp: u21) ?ControlSpec {
    if (cp < 0x20) return C0_CONTROL_TABLE[cp];
    if (cp == 0x7F) return .{ .abbr = "DEL", .label = "Delete", .official = "DELETE" };
    if (cp >= 0x80 and cp <= 0x9F) {
        return .{ .abbr = "C1", .label = "C1 Control", .official = "C1 CONTROL CHARACTER" };
    }
    return switch (cp) {
        0x00AD => .{ .abbr = "SHY", .label = "Soft Hyphen", .official = "SOFT HYPHEN" },
        0x061C => .{ .abbr = "ALM", .label = "Arabic Letter Mark", .official = "ARABIC LETTER MARK" },
        0x200B => .{ .abbr = "ZWSP", .label = "Zero Width Space", .official = "ZERO WIDTH SPACE" },
        0x200C => .{ .abbr = "ZWNJ", .label = "Zero Width Non-Joiner", .official = "ZERO WIDTH NON-JOINER" },
        0x200D => .{ .abbr = "ZWJ", .label = "Zero Width Joiner", .official = "ZERO WIDTH JOINER" },
        0x200E => .{ .abbr = "LRM", .label = "Left-to-Right Mark", .official = "LEFT-TO-RIGHT MARK" },
        0x200F => .{ .abbr = "RLM", .label = "Right-to-Left Mark", .official = "RIGHT-TO-LEFT MARK" },
        0x2028 => .{ .abbr = "LS", .label = "Line Separator", .official = "LINE SEPARATOR" },
        0x2029 => .{ .abbr = "PS", .label = "Paragraph Separator", .official = "PARAGRAPH SEPARATOR" },
        0x202A => .{ .abbr = "LRE", .label = "Left-to-Right Embedding", .official = "LEFT-TO-RIGHT EMBEDDING" },
        0x202B => .{ .abbr = "RLE", .label = "Right-to-Left Embedding", .official = "RIGHT-TO-LEFT EMBEDDING" },
        0x202C => .{ .abbr = "PDF", .label = "Pop Directional Formatting", .official = "POP DIRECTIONAL FORMATTING" },
        0x202D => .{ .abbr = "LRO", .label = "Left-to-Right Override", .official = "LEFT-TO-RIGHT OVERRIDE" },
        0x202E => .{ .abbr = "RLO", .label = "Right-to-Left Override", .official = "RIGHT-TO-LEFT OVERRIDE" },
        0x2060 => .{ .abbr = "WJ", .label = "Word Joiner", .official = "WORD JOINER" },
        0x2066 => .{ .abbr = "LRI", .label = "Left-to-Right Isolate", .official = "LEFT-TO-RIGHT ISOLATE" },
        0x2067 => .{ .abbr = "RLI", .label = "Right-to-Left Isolate", .official = "RIGHT-TO-LEFT ISOLATE" },
        0x2068 => .{ .abbr = "FSI", .label = "First Strong Isolate", .official = "FIRST STRONG ISOLATE" },
        0x2069 => .{ .abbr = "PDI", .label = "Pop Directional Isolate", .official = "POP DIRECTIONAL ISOLATE" },
        0xFEFF => .{ .abbr = "BOM", .label = "Byte Order Mark / ZWNBSP", .official = "ZERO WIDTH NO-BREAK SPACE" },
        else => if ((cp >= 0xFE00 and cp <= 0xFE0F) or (cp >= 0xE0100 and cp <= 0xE01EF))
            .{ .abbr = "VS", .label = "Variation Selector", .official = "VARIATION SELECTOR" }
        else if (cp >= 0xE0000 and cp <= 0xE007F)
            .{ .abbr = "TAG", .label = "Tag Character", .official = "TAG CHARACTER" }
        else
            null,
    };
}

/// Resolves the official uppercase Unicode 16.0 name for printable ASCII (`0x20..0x7E`).
fn lookupPrintableAsciiName(cp: u8, scratch: *[40]u8) ?[]const u8 {
    if (cp >= 'A' and cp <= 'Z') {
        return std.fmt.bufPrint(scratch, "LATIN CAPITAL LETTER {c}", .{cp}) catch null;
    }
    if (cp >= 'a' and cp <= 'z') {
        return std.fmt.bufPrint(scratch, "LATIN SMALL LETTER {c}", .{cp - 32}) catch null;
    }
    if (cp >= '0' and cp <= '9') {
        return ASCII_DIGIT_NAMES[cp - '0'];
    }
    return switch (cp) {
        ' ' => "SPACE",
        '!' => "EXCLAMATION MARK",
        '"' => "QUOTATION MARK",
        '#' => "NUMBER SIGN",
        '$' => "DOLLAR SIGN",
        '%' => "PERCENT SIGN",
        '&' => "AMPERSAND",
        '\'' => "APOSTROPHE",
        '(' => "LEFT PARENTHESIS",
        ')' => "RIGHT PARENTHESIS",
        '*' => "ASTERISK",
        '+' => "PLUS SIGN",
        ',' => "COMMA",
        '-' => "HYPHEN-MINUS",
        '.' => "FULL STOP",
        '/' => "SOLIDUS",
        ':' => "COLON",
        ';' => "SEMICOLON",
        '<' => "LESS-THAN SIGN",
        '=' => "EQUALS SIGN",
        '>' => "GREATER-THAN SIGN",
        '?' => "QUESTION MARK",
        '@' => "COMMERCIAL AT",
        '[' => "LEFT SQUARE BRACKET",
        '\\' => "REVERSE SOLIDUS",
        ']' => "RIGHT SQUARE BRACKET",
        '^' => "CIRCUMFLEX ACCENT",
        '_' => "LOW LINE",
        '`' => "GRAVE ACCENT",
        '{' => "LEFT CURLY BRACKET",
        '|' => "VERTICAL LINE",
        '}' => "RIGHT CURLY BRACKET",
        '~' => "TILDE",
        else => null,
    };
}

/// Resolves the official Unicode 16.0 name for `cp` via curated binary search + Unicode §4.8 algorithmic rules.
fn resolveUnicodeOfficialName(cp: u21, scratch: *[80]u8) ?[]const u8 {
    if (cp < 0x20) return C0_CONTROL_TABLE[cp].official;
    if (cp == 0x7F) return "DELETE";
    if (cp >= 0x20 and cp <= 0x7E) {
        var ascii_buf: [40]u8 = undefined;
        if (lookupPrintableAsciiName(@intCast(cp), &ascii_buf)) |nm| {
            @memcpy(scratch[0..nm.len], nm);
            return scratch[0..nm.len];
        }
    }

    // Greek & Coptic (`U+0391..U+03A9` excluding reserved `U+03A2`, and `U+03B1..U+03C9`):
    if (cp >= 0x0391 and cp <= 0x03A9 and cp != 0x03A2) {
        return std.fmt.bufPrint(scratch, "GREEK CAPITAL LETTER {s}", .{GREEK_BASE_NAMES[cp - 0x0391]}) catch null;
    }
    if (cp >= 0x03B1 and cp <= 0x03C9) {
        const idx = cp - 0x03B1;
        if (idx == 17) return "GREEK SMALL LETTER FINAL SIGMA";
        return std.fmt.bufPrint(scratch, "GREEK SMALL LETTER {s}", .{GREEK_BASE_NAMES[idx]}) catch null;
    }

    // Binary search `CURATED_SCALAR_NAMES`:
    var lo: usize = 0;
    var hi: usize = CURATED_SCALAR_NAMES.len;
    while (lo < hi) {
        const mid = lo + (hi - lo) / 2;
        const entry = CURATED_SCALAR_NAMES[mid];
        if (entry.cp == cp) return entry.name;
        if (entry.cp < cp) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }

    // Algorithmic Unicode Standard §4.8 names (Hangul, CJK Unified Ideographs, Braille, Variation Selectors):
    if (cp >= 0xAC00 and cp <= 0xD7A3) {
        const syl_idx: u32 = cp - 0xAC00;
        const l_idx = syl_idx / 588;
        const v_idx = (syl_idx % 588) / 28;
        const t_idx = syl_idx % 28;
        return std.fmt.bufPrint(
            scratch,
            "HANGUL SYLLABLE {s}{s}{s}",
            .{ HANGUL_JAMO_L[l_idx], HANGUL_JAMO_V[v_idx], HANGUL_JAMO_T[t_idx] },
        ) catch null;
    }
    if ((cp >= 0x3400 and cp <= 0x4DBF) or (cp >= 0x4E00 and cp <= 0x9FFF) or
        (cp >= 0x20000 and cp <= 0x323AF))
    {
        return std.fmt.bufPrint(scratch, "CJK UNIFIED IDEOGRAPH-{X:0>4}", .{cp}) catch null;
    }
    if (cp >= 0x2800 and cp <= 0x28FF) {
        const pat_bits: u8 = @intCast(cp - 0x2800);
        if (pat_bits == 0) return "BRAILLE PATTERN BLANK";
        var digits_buf: [8]u8 = undefined;
        var d_len: usize = 0;
        var bit_i: u4 = 0;
        while (bit_i < 8) : (bit_i += 1) {
            if ((pat_bits & (@as(u8, 1) << @intCast(bit_i))) != 0) {
                digits_buf[d_len] = @as(u8, '1') + @as(u8, @intCast(bit_i));
                d_len += 1;
            }
        }
        return std.fmt.bufPrint(scratch, "BRAILLE PATTERN DOTS-{s}", .{digits_buf[0..d_len]}) catch null;
    }
    if (cp >= 0xFE00 and cp <= 0xFE0F) {
        return std.fmt.bufPrint(scratch, "VARIATION SELECTOR-{d}", .{cp - 0xFE00 + 1}) catch null;
    }
    if (cp >= 0xE0100 and cp <= 0xE01EF) {
        return std.fmt.bufPrint(scratch, "VARIATION SELECTOR-{d}", .{cp - 0xE0100 + 17}) catch null;
    }
    return null;
}

/// Resolves the official Unicode 16.0 block name containing `cp` via binary search.
fn resolveUnicodeBlockName(cp: u21) ?[]const u8 {
    var lo: usize = 0;
    var hi: usize = UNICODE_BLOCKS.len;
    while (lo < hi) {
        const mid = lo + (hi - lo) / 2;
        const entry = UNICODE_BLOCKS[mid];
        if (cp < entry.lo) {
            hi = mid;
        } else if (cp > entry.hi) {
            lo = mid + 1;
        } else {
            return entry.block_name;
        }
    }
    return null;
}

/// Formats `ScriptTag` into a human-readable script label for confusable warnings.
fn formatScriptTagLabel(tag: ScriptTag) []const u8 {
    return switch (tag) {
        .common_punct => "typographic punctuation",
        .latin_ext => "Latin extension",
        .cyrillic => "Cyrillic",
        .greek => "Greek",
        .cherokee => "Cherokee",
        .armenian => "Armenian",
        .hebrew => "Hebrew",
        .cjk_kana => "CJK / Kana",
        .other_script => "non-Latin script",
    };
}

/// Writes `cp` (optionally prefixed by `◌` `U+25CC`) with HTML entity escaping for Markdown/HTML metacharacters.
fn writeSafeHtmlGlyph(writer: *std.Io.Writer, cp: u21, with_dotted_circle: bool) !void {
    if (with_dotted_circle) {
        try writer.writeAll("\xe2\x97\x8c");
    }
    if (cp < 0x80) {
        const ascii_ch: u8 = @intCast(cp);
        switch (ascii_ch) {
            '&' => try writer.writeAll("&amp;"),
            '<' => try writer.writeAll("&lt;"),
            '>' => try writer.writeAll("&gt;"),
            '"' => try writer.writeAll("&quot;"),
            '*', '_', '`', '~', '\\', '|', '[', ']', '#' => try writer.print("&#{d};", .{ascii_ch}),
            else => try writer.writeByte(ascii_ch),
        }
        return;
    }
    var utf8_buf: [4]u8 = undefined;
    const n = std.unicode.utf8Encode(cp, &utf8_buf) catch return;
    try writer.writeAll(utf8_buf[0..n]);
}

/// Formats an 8-bit integer as `0bXXXX_XXXX` into `out_buf`.
fn formatBinaryByte(byte_val: u8, out_buf: *[11]u8) []const u8 {
    out_buf[0] = '0';
    out_buf[1] = 'b';
    var bit_i: usize = 0;
    while (bit_i < 8) : (bit_i += 1) {
        const out_pos: usize = 2 + bit_i + (if (bit_i >= 4) @as(usize, 1) else 0);
        const shift: u3 = @intCast(7 - bit_i);
        out_buf[out_pos] = if (((byte_val >> shift) & 1) != 0) '1' else '0';
    }
    out_buf[6] = '_';
    return out_buf[0..11];
}

/// Builds the complete CommonMark hover card for a validated Unicode scalar `cp`.
fn renderUnicodeScalarHover(
    arena_alloc: std.mem.Allocator,
    cp: u21,
    include_binary_byte: bool,
    warn_raw_utf8_byte: bool,
) ![]const u8 {
    var md_buf = std.Io.Writer.Allocating.init(arena_alloc);
    const mw = &md_buf.writer;

    // [1] Primary glyph showcase (`sans` vs `mono`, space width bars, combining `◌`, or control badge):
    if (lookupControlOrInvisible(cp)) |ctrl| {
        if (cp < 0x20) {
            var pic_utf8: [4]u8 = undefined;
            const pic_len = std.unicode.utf8Encode(@as(u21, 0x2400) + cp, &pic_utf8) catch 0;
            try mw.print("`{s}` **{s}** ({s})", .{ pic_utf8[0..pic_len], ctrl.abbr, ctrl.label });
        } else if (cp == 0x7F) {
            try mw.print("`\xe2\x90\xa1` **{s}** ({s})", .{ ctrl.abbr, ctrl.label });
        } else {
            try mw.print("`{s}` **{s}**", .{ ctrl.abbr, ctrl.label });
        }
    } else if (isSpaceScalar(cp)) {
        var sp_utf8: [4]u8 = undefined;
        const sp_len = std.unicode.utf8Encode(cp, &sp_utf8) catch 0;
        try mw.print(
            "**sans:** |{s}| • **mono:** <code>|{s}|</code>",
            .{ sp_utf8[0..sp_len], sp_utf8[0..sp_len] },
        );
    } else {
        const use_circle = isCombiningMarkScalar(cp);
        try mw.writeAll("**sans:** ");
        try writeSafeHtmlGlyph(mw, cp, use_circle);
        try mw.writeAll(" <i>");
        try writeSafeHtmlGlyph(mw, cp, use_circle);
        try mw.writeAll("</i> <b>");
        try writeSafeHtmlGlyph(mw, cp, use_circle);
        try mw.writeAll("</b> • **mono:** <code>");
        try writeSafeHtmlGlyph(mw, cp, use_circle);
        try mw.writeAll("</code> <i><code>");
        try writeSafeHtmlGlyph(mw, cp, use_circle);
        try mw.writeAll("</code></i> <b><code>");
        try writeSafeHtmlGlyph(mw, cp, use_circle);
        try mw.writeAll("</code></b>");
    }

    // [2] Security / confusable / raw-UTF-8-byte warnings (tinted in `editorWarning-foreground`):
    if (warn_raw_utf8_byte) {
        try mw.print(
            "\n\n⚠ Raw byte `>= 0x80` in UTF-8 literal; write `\\u{{{X:0>4}}}` for `U+{X:0>4}`",
            .{ cp, cp },
        );
    } else if (unicode_confusables.isTrojanControlCodepoint(cp, 1)) {
        const is_bidi = (cp >= 0x202A and cp <= 0x202E) or
            (cp >= 0x2066 and cp <= 0x2069) or
            cp == 0x200E or cp == 0x200F or cp == 0x061C;
        if (is_bidi) {
            try mw.writeAll("\n\n⚠ Bidirectional control character (`W0102`)");
        } else if (cp == 0xFE0F) {
            try mw.writeAll("\n\n⚠ Colored-emoji variation selector (`W0102`)");
        } else {
            try mw.writeAll("\n\n⚠ Invisible zero-width format character (`W0102`)");
        }
    } else if (cp >= 0x80) {
        if (unicode_confusables.lookupConfusable(cp)) |conf| {
            var skel_buf: [3]u8 = undefined;
            const skel = conf.writeSkeleton(&skel_buf);
            try mw.print(
                "\n\n⚠ Confusable with ASCII `{s}` ({s})",
                .{ skel, formatScriptTagLabel(conf.scriptTag()) },
            );
        }
    }

    // [3] Muted `<sub>` footer with official name (or block), hex/dec/(bin) notations, and UTF-8 bytes:
    var name_scratch: [80]u8 = undefined;
    const official_opt = resolveUnicodeOfficialName(cp, &name_scratch);
    const block_opt = resolveUnicodeBlockName(cp);

    var utf8_bytes: [4]u8 = undefined;
    const utf8_len = std.unicode.utf8Encode(cp, &utf8_bytes) catch 0;

    try mw.writeAll("\n\n---\n\n<sub>");
    if (official_opt) |off_name| {
        try mw.print("{s} • ", .{off_name});
    } else if (block_opt) |blk_name| {
        try mw.print("{s} • ", .{blk_name});
    }

    try mw.print("`U+{X:0>4}` · `0x{X}` · `{d}`", .{ cp, cp, cp });
    if (include_binary_byte and cp <= 0xFF) {
        var bin_buf: [11]u8 = undefined;
        try mw.print(" · `{s}`", .{formatBinaryByte(@intCast(cp), &bin_buf)});
    }

    if (utf8_len > 0) {
        try mw.writeAll(" • **UTF-8:** `");
        for (utf8_bytes[0..utf8_len], 0..) |b_val, b_idx| {
            if (b_idx > 0) try mw.writeByte(' ');
            try mw.print("{X:0>2}", .{b_val});
        }
        try mw.writeByte('`');
    }
    try mw.writeAll("</sub>");

    return md_buf.written();
}

// ------------------------------------- PUBLIC API --------------------------------------

/// Scans a string/char/byte literal token `[tok_start, tok_end)` and builds a hover card when `cursor_byte` is on `\u{…}` or `\x…`.
pub fn tryBuildLiteralEscapeHover(
    arena_alloc: std.mem.Allocator,
    file_id: FileId,
    source: []const u8,
    tok_kind: TokenKind,
    tok_start: u32,
    tok_end: u32,
    cursor_byte: u32,
) !?EscapeHoverCard {
    const start_idx = @min(@as(usize, tok_start), source.len);
    const end_idx = @min(@max(@as(usize, tok_end), start_idx), source.len);
    if (end_idx - start_idx < 3 or cursor_byte < tok_start or cursor_byte > tok_end) return null;

    const raw_tok = source[start_idx..end_idx];
    // Raw string literals (`r"…"`, `r#"…"#`, `br"…"`, `br#"…"#`) treat `\` literally:
    if (std.mem.startsWith(u8, raw_tok, "r\"") or std.mem.startsWith(u8, raw_tok, "r#") or
        std.mem.startsWith(u8, raw_tok, "br\"") or std.mem.startsWith(u8, raw_tok, "br#"))
    {
        return null;
    }

    const is_byte_mode = tok_kind == .byte_lit or tok_kind == .byte_string_lit or
        std.mem.startsWith(u8, raw_tok, "b'") or std.mem.startsWith(u8, raw_tok, "b\"");
    const is_fmt_mode = tok_kind == .fmt_string_lit or
        std.mem.startsWith(u8, raw_tok, "f\"") or std.mem.startsWith(u8, raw_tok, "f#");

    // Strip prefix (`b`, `f`, `#*`) and outer quote delimiters:
    var body_start = start_idx;
    if (body_start < end_idx and (source[body_start] == 'b' or source[body_start] == 'f')) {
        body_start += 1;
    }
    var guard_hashes: usize = 0;
    while (body_start < end_idx and source[body_start] == '#') : (body_start += 1) {
        guard_hashes += 1;
    }
    if (body_start >= end_idx or (source[body_start] != '"' and source[body_start] != '\'')) {
        return null;
    }
    const quote_ch = source[body_start];
    body_start += 1;

    var body_end = end_idx;
    if (body_end >= body_start + 1 + guard_hashes and source[body_end - 1 - guard_hashes] == quote_ch) {
        body_end -= 1 + guard_hashes;
    }

    var pos = body_start;
    while (pos < body_end) {
        if (is_fmt_mode and source[pos] == '{') {
            if (pos + 1 < body_end and source[pos + 1] == '{') {
                pos += 2;
                continue;
            }
            pos = skipFmtHole(source, pos, body_end);
            continue;
        }
        if (is_fmt_mode and pos + 1 < body_end and source[pos] == '}' and source[pos + 1] == '}') {
            pos += 2;
            continue;
        }
        if (source[pos] != '\\') {
            pos += 1;
            continue;
        }

        const esc_start = pos;
        if (pos + 1 >= body_end) break;
        const esc_tag = source[pos + 1];

        if (esc_tag == 'x') {
            var esc_end = pos + 2;
            if (pos + 4 <= body_end and isHexByte(source[pos + 2]) and isHexByte(source[pos + 3])) {
                esc_end = pos + 4;
            } else {
                while (esc_end < body_end and esc_end < pos + 4 and
                    std.ascii.isAlphanumeric(source[esc_end])) : (esc_end += 1)
                {}
            }
            const is_cursor_hit = (cursor_byte >= esc_start and cursor_byte < esc_end) or
                (cursor_byte == esc_end and (esc_end >= body_end or source[esc_end] != '\\'));
            if (is_cursor_hit) {
                const esc_span = Span.init(file_id, @intCast(esc_start), @intCast(esc_end));
                const raw_esc = source[esc_start..esc_end];
                if (esc_end - esc_start != 4 or parseHexSliceU32(source[pos + 2 .. esc_end]) == null) {
                    const err_md = try std.fmt.allocPrint(
                        arena_alloc,
                        "`{s}`\n\n✗ Malformed hex escape; expected two hexadecimal digits (`\\x00`..`\\xFF`)",
                        .{raw_esc},
                    );
                    return .{ .span = esc_span, .markdown = err_md };
                }
                const byte_val: u8 = @intCast(parseHexSliceU32(source[pos + 2 .. esc_end]).?);
                if (is_byte_mode and byte_val >= 0x80) {
                    var bin_buf: [11]u8 = undefined;
                    const byte_md = try std.fmt.allocPrint(
                        arena_alloc,
                        "**byte** `0x{X:0>2}`\n\n---\n\n" ++
                            "<sub>`0x{X:0>2}` · `{d}` · `0o{o:0>3}` · `{s}` • non-ASCII byte</sub>",
                        .{ byte_val, byte_val, byte_val, byte_val, formatBinaryByte(byte_val, &bin_buf) },
                    );
                    return .{ .span = esc_span, .markdown = byte_md };
                }
                return .{
                    .span = esc_span,
                    .markdown = try renderUnicodeScalarHover(
                        arena_alloc,
                        @as(u21, byte_val),
                        true,
                        !is_byte_mode and byte_val >= 0x80,
                    ),
                };
            }
            pos = esc_end;
            continue;
        }

        if (esc_tag == 'u') {
            var esc_end = pos + 2;
            var hex_start: ?usize = null;
            var hex_end: ?usize = null;
            var has_closing_brace = false;
            if (pos + 2 < body_end and source[pos + 2] == '{') {
                const h_start = pos + 3;
                var scan = h_start;
                const scan_limit = @min(body_end, h_start + 12);
                while (scan < scan_limit and source[scan] != '}' and
                    source[scan] != '\\' and source[scan] != '\n' and source[scan] != '\r') : (scan += 1)
                {}
                hex_start = h_start;
                hex_end = scan;
                if (scan < body_end and source[scan] == '}') {
                    has_closing_brace = true;
                    esc_end = scan + 1;
                } else {
                    esc_end = scan;
                }
            }

            const is_cursor_hit = (cursor_byte >= esc_start and cursor_byte < esc_end) or
                (cursor_byte == esc_end and (esc_end >= body_end or source[esc_end] != '\\'));
            if (is_cursor_hit) {
                const esc_span = Span.init(file_id, @intCast(esc_start), @intCast(esc_end));
                const raw_esc = source[esc_start..esc_end];
                if (is_byte_mode) {
                    const byte_err = try std.fmt.allocPrint(
                        arena_alloc,
                        "`{s}`\n\n✗ Unicode escape `{s}` is not allowed in byte literals (`E0117`); use `\\x00`..`\\xFF`",
                        .{ raw_esc, raw_esc },
                    );
                    return .{ .span = esc_span, .markdown = byte_err };
                }
                if (!has_closing_brace or hex_start == null or hex_end == null or
                    hex_end.? == hex_start.? or (hex_end.? - hex_start.?) > 6)
                {
                    const syn_err = try std.fmt.allocPrint(
                        arena_alloc,
                        "`{s}`\n\n✗ Malformed Unicode escape; expected `\\u{{HEX}}` with 1..6 hex digits",
                        .{raw_esc},
                    );
                    return .{ .span = esc_span, .markdown = syn_err };
                }
                const raw_cp = parseHexSliceU32(source[hex_start.?..hex_end.?]) orelse {
                    const hex_err = try std.fmt.allocPrint(
                        arena_alloc,
                        "`{s}`\n\n✗ Invalid hexadecimal digits in Unicode escape `{s}`",
                        .{ raw_esc, raw_esc },
                    );
                    return .{ .span = esc_span, .markdown = hex_err };
                };
                if (raw_cp > 0x10FFFF) {
                    const range_err = try std.fmt.allocPrint(
                        arena_alloc,
                        "`{s}`\n\n✗ Out-of-range Unicode codepoint `0x{X}` (maximum valid scalar is `U+10FFFF`)",
                        .{ raw_esc, raw_cp },
                    );
                    return .{ .span = esc_span, .markdown = range_err };
                }
                if (raw_cp >= 0xD800 and raw_cp <= 0xDFFF) {
                    const surr_err = try std.fmt.allocPrint(
                        arena_alloc,
                        "`{s}`\n\n✗ UTF-16 surrogate half `U+{X:0>4}` is not a valid Unicode scalar value",
                        .{ raw_esc, raw_cp },
                    );
                    return .{ .span = esc_span, .markdown = surr_err };
                }
                return .{
                    .span = esc_span,
                    .markdown = try renderUnicodeScalarHover(arena_alloc, @intCast(raw_cp), false, false),
                };
            }
            pos = esc_end;
            continue;
        }

        // Consume standard 2-byte escapes (`\\`, `\"`, `\'`, `\n`, `\r`, `\t`, `\0`) atomically:
        pos += 2;
    }
    return null;
}

// ---------------------------------------- TESTS ----------------------------------------

test "unicode_escape_hover: printable, dot/asterisk, space, control, confusable, byte, and raw-string guards" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const fid = FileId.fromInt(1);

    // [1] Printable Greek `\u{03BB}` (`λ`): sans + mono regular/italic/bold without middle dots + official name:
    const src_lambda = "\"hello \\u{03BB}\"";
    const h_lambda = (try tryBuildLiteralEscapeHover(
        alloc,
        fid,
        src_lambda,
        .string_lit,
        0,
        @intCast(src_lambda.len),
        9,
    )).?;
    try std.testing.expectEqual(@as(u32, 7), h_lambda.span.start_byte);
    try std.testing.expectEqual(@as(u32, 15), h_lambda.span.end_byte);
    try std.testing.expect(std.mem.indexOf(u8, h_lambda.markdown, "**sans:** λ <i>λ</i> <b>λ</b>") != null);
    try std.testing.expect(
        std.mem.indexOf(u8, h_lambda.markdown, "**mono:** <code>λ</code> <i><code>λ</code></i> <b><code>λ</code></b>") != null,
    );
    try std.testing.expect(std.mem.indexOf(u8, h_lambda.markdown, "GREEK SMALL LETTER LAMDA") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_lambda.markdown, "`U+03BB`") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_lambda.markdown, "**UTF-8:** `CE BB`") != null);

    // [2] Space `\u{2004}`: `|<sp>|` framing in sans & mono:
    const src_sp = "'\\u{2004}'";
    const h_sp = (try tryBuildLiteralEscapeHover(
        alloc,
        fid,
        src_sp,
        .char_lit,
        0,
        @intCast(src_sp.len),
        3,
    )).?;
    try std.testing.expect(std.mem.indexOf(u8, h_sp.markdown, "**sans:** |\u{2004}| • **mono:** <code>|\u{2004}|</code>") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_sp.markdown, "THREE-PER-EM SPACE") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_sp.markdown, "`E2 80 84`") != null);

    // [3] Markdown metacharacter `\x2A` (`*`) escapes safely via `&#42;` without breaking Markdown emphasis:
    const src_star = "'\\x2A'";
    const h_star = (try tryBuildLiteralEscapeHover(
        alloc,
        fid,
        src_star,
        .char_lit,
        0,
        @intCast(src_star.len),
        2,
    )).?;
    try std.testing.expect(std.mem.indexOf(u8, h_star.markdown, "&#42;") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_star.markdown, "ASTERISK") != null);

    // [4] Control `\x1B` (`ESC`), Confusable `\u{0430}` (`⚠`), Bidi `\u{202E}` (`⚠`), and Byte `b"\xFF"` / `b"\u{41}"` (`✗`):
    const src_esc = "\"\\x1B[31m\"";
    const h_esc = (try tryBuildLiteralEscapeHover(alloc, fid, src_esc, .string_lit, 0, @intCast(src_esc.len), 2)).?;
    try std.testing.expect(std.mem.indexOf(u8, h_esc.markdown, "**ESC** (Escape)") != null);

    const src_conf = "\"\\u{0430}\"";
    const h_conf = (try tryBuildLiteralEscapeHover(alloc, fid, src_conf, .string_lit, 0, @intCast(src_conf.len), 3)).?;
    try std.testing.expect(std.mem.indexOf(u8, h_conf.markdown, "⚠ Confusable with ASCII `a` (Cyrillic)") != null);

    const src_bidi = "\"\\u{202E}\"";
    const h_bidi = (try tryBuildLiteralEscapeHover(alloc, fid, src_bidi, .string_lit, 0, @intCast(src_bidi.len), 3)).?;
    try std.testing.expect(std.mem.indexOf(u8, h_bidi.markdown, "⚠ Bidirectional control character") != null);

    const src_raw_byte = "b\"\\xFF\"";
    const h_raw_byte = (try tryBuildLiteralEscapeHover(alloc, fid, src_raw_byte, .byte_string_lit, 0, @intCast(src_raw_byte.len), 3)).?;
    try std.testing.expect(std.mem.indexOf(u8, h_raw_byte.markdown, "**byte** `0xFF`") != null);
    try std.testing.expect(std.mem.indexOf(u8, h_raw_byte.markdown, "`0b1111_1111`") != null);

    const src_bad_byte_u = "b\"\\u{0041}\"";
    const h_bad_u = (try tryBuildLiteralEscapeHover(alloc, fid, src_bad_byte_u, .byte_string_lit, 0, @intCast(src_bad_byte_u.len), 4)).?;
    try std.testing.expect(std.mem.indexOf(u8, h_bad_u.markdown, "✗ Unicode escape") != null);

    // [5] Escaped backslash `"\\u{03BB}"`, raw string `r#"\u{03BB}"#`, and `\n` return `null`:
    const src_escaped_bs = "\"\\\\u{03BB}\"";
    try std.testing.expect(
        (try tryBuildLiteralEscapeHover(alloc, fid, src_escaped_bs, .string_lit, 0, @intCast(src_escaped_bs.len), 5)) == null,
    );
    const src_raw_str = "r#\"\\u{03BB}\"#";
    try std.testing.expect(
        (try tryBuildLiteralEscapeHover(alloc, fid, src_raw_str, .string_lit, 0, @intCast(src_raw_str.len), 5)) == null,
    );
    const src_nl = "\"hello\\nworld\"";
    try std.testing.expect(
        (try tryBuildLiteralEscapeHover(alloc, fid, src_nl, .string_lit, 0, @intCast(src_nl.len), 7)) == null,
    );
}
