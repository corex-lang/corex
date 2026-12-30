//! Lossless Concrete Syntax Tree, Token Buffer & Abstract Syntax Tree Arenas
//!
//! Defines the 123-variant CoreX `TokenKind` taxonomy, 12-byte SoA `TokenRecord` and 8-byte `TriviaPiece`
//! tables (`TokenBuffer`), 10-byte SoA `CstNodeRecord` arena with bounded non-recursive `ParseState` stack
//! (`LosslessCstArena`), and 13-byte SoA `AstNode` store with `extra_data` trail (`AstArena` / `AstStore`).
//!
//! All multi-field syntax records omit artificial padding fields so `std.MultiArrayList` decomposes them
//! into dense, zero-padding Structure-of-Arrays (SoA) columns with $O(1)$ index access and subtree skipping.

const std = @import("std");
const mem = @import("mem_foundation.zig");

const FileId = mem.FileId;
const TokenIndex = mem.TokenIndex;
const TokenId = mem.TokenId;
const CstNodeIndex = mem.CstNodeIndex;
const CstNodeId = mem.CstNodeId;
const NodeIndex = mem.NodeIndex;
const AstNodeId = mem.AstNodeId;
const ExtraIndex = mem.ExtraIndex;
const PackedOperand = mem.PackedOperand;
const Span = mem.Span;

// ---------------------------------------- TYPES ----------------------------------------

// -------------------- Token & Trivia Types --------------------

/// Authoritative 123-variant lexical token kind table (`0..122`, `DR-26` §2.1, `DR-29` §3.1, `DR-30` §2.1, `DR-31` §2.3, `DR-32` §2.1).
pub const TokenKind = enum(u8) {
    /// Keyword `pub` (`0`).
    kw_pub = 0,
    /// Keyword `use` (`1`).
    kw_use = 1,
    /// Keyword `as` (`2`).
    kw_as = 2,
    /// Keyword `fn` (`3`).
    kw_fn = 3,
    /// Keyword `struct` (`4`).
    kw_struct = 4,
    /// Keyword `enum` (`5`).
    kw_enum = 5,
    /// Keyword `union` (`6`).
    kw_union = 6,
    /// Keyword `trait` (`7`).
    kw_trait = 7,
    /// Keyword `impl` (`8`).
    kw_impl = 8,
    /// Keyword `type` (`9`).
    kw_type = 9,
    /// Keyword `const` (`10`).
    kw_const = 10,
    /// Keyword `let` (`11`).
    kw_let = 11,
    /// Keyword `var` (`12`).
    kw_var = 12,
    /// Keyword `bit_field` (`13`).
    kw_bit_field = 13,
    /// Keyword `comptime` (`14`).
    kw_comptime = 14,
    /// Keyword `subscript` (`15`).
    kw_subscript = 15,
    /// Keyword `mut` (`16`).
    kw_mut = 16,
    /// Keyword `own` (`17`).
    kw_own = 17,
    /// Match arm guard keyword `where` (`18`).
    kw_where = 18,
    /// Keyword `extern` (`19`).
    kw_extern = 19,
    /// Keyword `async` (`20`).
    kw_async = 20,
    /// Keyword `await` (`21`).
    kw_await = 21,
    /// Keyword `unsafe` (`22`).
    kw_unsafe = 22,
    /// Keyword `defer` (`23`).
    kw_defer = 23,
    /// Keyword `errdefer` (`24`).
    kw_errdefer = 24,
    /// Keyword `is` (`25`).
    kw_is = 25,
    /// Keyword `with` (`26`).
    kw_with = 26,
    /// Keyword `context` (`27`).
    kw_context = 27,
    /// Keyword `if` (`28`).
    kw_if = 28,
    /// Keyword `else` (`29`).
    kw_else = 29,
    /// Keyword `match` (`30`).
    kw_match = 30,
    /// Keyword `for` (`31`).
    kw_for = 31,
    /// Keyword `in` (`32`).
    kw_in = 32,
    /// Keyword `while` (`33`).
    kw_while = 33,
    /// Keyword `loop` (`34`).
    kw_loop = 34,
    /// Keyword `return` (`35`).
    kw_return = 35,
    /// Keyword `break` (`36`).
    kw_break = 36,
    /// Keyword `continue` (`37`).
    kw_continue = 37,
    /// Keyword `catch` (`38`).
    kw_catch = 38,
    /// Keyword `orelse` (`39`).
    kw_orelse = 39,
    /// Keyword `unreachable` (`40`).
    kw_unreachable = 40,
    /// Keyword `yield` (`41`).
    kw_yield = 41,
    /// Boolean literal keyword `true` (`42`).
    kw_true = 42,
    /// Boolean literal keyword `false` (`43`).
    kw_false = 43,
    /// Logical operator keyword `and` (`44`).
    kw_and = 44,
    /// Logical operator keyword `or` (`45`).
    kw_or = 45,
    /// Logical operator keyword `not` (`46`).
    kw_not = 46,
    /// Value receiver keyword `self` (`47`).
    kw_self_val = 47,
    /// Type receiver keyword `Self` (`48`).
    kw_self_type = 48,
    /// Built-in primitive type keyword (`i8`..`f64`, `bool`, `char`, `str`, `never`, `unit`, `opaque`) (`49`).
    prim_type = 49,
    /// Lowercase `snake_case` value/function/module identifier (`50`).
    ident = 50,
    /// `PascalCase` type, trait, or enum variant identifier (`51`).
    type_ident = 51,
    /// `SCREAMING_SNAKE_CASE` compile-time constant identifier (`52`).
    const_ident = 52,
    /// Integer literal token (`53`).
    int_lit = 53,
    /// Floating-point literal token (`54`).
    float_lit = 54,
    /// Plain or raw UTF-8 string literal token (`"…"`, `r"…"`, `r#"…"#`) (`55`).
    string_lit = 55,
    /// Unicode scalar character literal token (`56`).
    char_lit = 56,
    /// ASCII byte character literal token `b'…'` (`57`).
    byte_lit = 57,
    /// Raw or escaped byte string literal token (`b"…"`, `br"…"`, `br#"…"#`) (`58`).
    byte_string_lit = 58,
    /// Interpolated format string literal token (`f"…"`, `f#"…"#`) (`59`).
    fmt_string_lit = 59,
    /// Left curly brace `{` (`60`).
    lbrace = 60,
    /// Right curly brace `}` (`61`).
    rbrace = 61,
    /// Left parenthesis `(` (`62`).
    lparen = 62,
    /// Right parenthesis `)` (`63`).
    rparen = 63,
    /// Left square bracket `[` (`64`).
    lbracket = 64,
    /// Right square bracket `]` (`65`).
    rbracket = 65,
    /// Semicolon `;` (`66`).
    semi = 66,
    /// Comma `,` (`67`).
    comma = 67,
    /// Universal type and return-type colon `:` (`68`).
    colon = 68,
    /// Unified path, member, and contextual variant period `.` (`69`).
    dot = 69,
    /// Exclusive range or struct/slice rest spread operator `..` (`70`).
    dotdot = 70,
    /// Inclusive range operator `..=` (`71`).
    dotdoteq = 71,
    /// C variadic parameter ellipsis `...` (`72`).
    dotdotdot = 72,
    /// Single-expression callable, match arm, and inline conditional fat arrow `=>` (`73`).
    fat_arrow = 73,
    /// Attribute or compiler intrinsic introducer `@` (`74`).
    at = 74,
    /// Error propagation / optional postfix `?` (`75`).
    question = 75,
    /// Wildcard underscore `_` (`76`).
    underscore = 76,
    /// Inline condition and sub-pattern binding operator `:=` (`77`).
    colon_eq = 77,
    /// Slice/array length sentinel `$` (`78`).
    dollar = 78,
    /// Addition operator `+` (`79`).
    plus = 79,
    /// Subtraction / negation operator `-` (`80`).
    minus = 80,
    /// Multiplication / raw pointer / keyword-only zone / postfix `.*` operator `*` (`81`).
    star = 81,
    /// Division / module path / positional-only zone operator `/` (`82`).
    slash = 82,
    /// Remainder operator `%` (`83`).
    percent = 83,
    /// Wrapping addition operator `+%` (`84`).
    plus_percent = 84,
    /// Wrapping subtraction operator `-%` (`85`).
    minus_percent = 85,
    /// Wrapping multiplication operator `*%` (`86`).
    star_percent = 86,
    /// Saturating addition operator `+|` (`87`).
    plus_pipe = 87,
    /// Saturating subtraction operator `-|` (`88`).
    minus_pipe = 88,
    /// Saturating multiplication operator `*|` (`89`).
    star_pipe = 89,
    /// Equality comparison operator `==` (`90`).
    eqeq = 90,
    /// Inequality comparison operator `!=` (`91`).
    bang_eq = 91,
    /// Less-than operator `<` (`92`).
    lt = 92,
    /// Less-than-or-equal operator `<=` (`93`).
    le = 93,
    /// Greater-than operator `>` (`94`).
    gt = 94,
    /// Greater-than-or-equal operator `>=` (`95`).
    ge = 95,
    /// Bitwise AND / borrow / trait intersection bound operator `&` (`96`).
    amp = 96,
    /// Bitwise OR / closure / union bound delimiter `|` (`97`).
    pipe = 97,
    /// Zero-parameter closure delimiter `||` (`98`).
    pipepipe = 98,
    /// Bitwise XOR / symmetric `^label` control-flow label introducer `^` (`99`).
    caret = 99,
    /// Payload-first result type operator `!` (`T!E`) (`100`).
    bang = 100,
    /// Bitwise complement operator `~` (`101`).
    tilde = 101,
    /// Bitwise shift-left operator `<<` (`102`).
    shl = 102,
    /// Bitwise shift-right operator `>>` (`103`).
    shr = 103,
    /// Assignment operator `=` (`104`).
    eq = 104,
    /// Addition-assignment operator `+=` (`105`).
    plus_eq = 105,
    /// Subtraction-assignment operator `-=` (`106`).
    minus_eq = 106,
    /// Multiplication-assignment operator `*=` (`107`).
    star_eq = 107,
    /// Division-assignment operator `/=` (`108`).
    slash_eq = 108,
    /// Remainder-assignment operator `%=` (`109`).
    percent_eq = 109,
    /// Bitwise AND-assignment operator `&=` (`110`).
    amp_eq = 110,
    /// Bitwise OR-assignment operator `|=` (`111`).
    pipe_eq = 111,
    /// Bitwise XOR-assignment operator `^=` (`112`).
    caret_eq = 112,
    /// Shift-left-assignment operator `<<=` (`113`).
    shl_eq = 113,
    /// Shift-right-assignment operator `>>=` (`114`).
    shr_eq = 114,
    /// Wrapping addition-assignment operator `+%=` (`115`).
    plus_percent_eq = 115,
    /// Wrapping subtraction-assignment operator `-%=` (`116`).
    minus_percent_eq = 116,
    /// Wrapping multiplication-assignment operator `*%=` (`117`).
    star_percent_eq = 117,
    /// Saturating addition-assignment operator `+|=` (`118`).
    plus_pipe_eq = 118,
    /// Saturating subtraction-assignment operator `-|=` (`119`).
    minus_pipe_eq = 119,
    /// Saturating multiplication-assignment operator `*|=` (`120`).
    star_pipe_eq = 120,
    /// Lexer error recovery token (`121`).
    invalid_token = 121,
    /// End-of-file sentinel token (`122`).
    eof = 122,

    /// Alias for `.lbrace`.
    pub const l_brace: TokenKind = .lbrace;
    /// Alias for `.rbrace`.
    pub const r_brace: TokenKind = .rbrace;
    /// Alias for `.lparen`.
    pub const l_paren: TokenKind = .lparen;
    /// Alias for `.rparen`.
    pub const r_paren: TokenKind = .rparen;
    /// Alias for `.lbracket`.
    pub const l_bracket: TokenKind = .lbracket;
    /// Alias for `.rbracket`.
    pub const r_bracket: TokenKind = .rbracket;
    /// Alias for `.dotdot`.
    pub const dot_dot: TokenKind = .dotdot;
    /// Alias for `.dotdoteq`.
    pub const dot_dot_eq: TokenKind = .dotdoteq;
    /// Alias for `.dotdotdot`.
    pub const dot_dot_dot: TokenKind = .dotdotdot;
    /// Alias for `.eqeq`.
    pub const eq_eq: TokenKind = .eqeq;
    /// Alias for `.le`.
    pub const lt_eq: TokenKind = .le;
    /// Alias for `.ge`.
    pub const gt_eq: TokenKind = .ge;
    /// Alias for `.pipepipe`.
    pub const pipe_pipe: TokenKind = .pipepipe;
    /// Alias for `.invalid_token`.
    pub const invalid: TokenKind = .invalid_token;

    /// Returns `true` if `self` is one of the 49 reserved CoreX language keywords (`0..48`).
    pub inline fn isKeyword(self: TokenKind) bool {
        return @backingInt(self) <= @backingInt(TokenKind.kw_self_type);
    }

    /// Returns `true` if `self` is a lexical identifier token (`.ident`, `.type_ident`, or `.const_ident`).
    pub inline fn isIdentifier(self: TokenKind) bool {
        return self == .ident or self == .type_ident or self == .const_ident;
    }

    /// Returns the fixed canonical spelling for keywords and punctuation/operator tokens, or `null` for dynamic tokens.
    pub inline fn asSymbolText(self: TokenKind) ?[]const u8 {
        return switch (self) {
            .kw_pub => "pub",
            .kw_use => "use",
            .kw_as => "as",
            .kw_fn => "fn",
            .kw_struct => "struct",
            .kw_enum => "enum",
            .kw_union => "union",
            .kw_trait => "trait",
            .kw_impl => "impl",
            .kw_type => "type",
            .kw_const => "const",
            .kw_let => "let",
            .kw_var => "var",
            .kw_bit_field => "bit_field",
            .kw_comptime => "comptime",
            .kw_subscript => "subscript",
            .kw_mut => "mut",
            .kw_own => "own",
            .kw_where => "where",
            .kw_extern => "extern",
            .kw_async => "async",
            .kw_await => "await",
            .kw_unsafe => "unsafe",
            .kw_defer => "defer",
            .kw_errdefer => "errdefer",
            .kw_is => "is",
            .kw_with => "with",
            .kw_context => "context",
            .kw_if => "if",
            .kw_else => "else",
            .kw_match => "match",
            .kw_for => "for",
            .kw_in => "in",
            .kw_while => "while",
            .kw_loop => "loop",
            .kw_return => "return",
            .kw_break => "break",
            .kw_continue => "continue",
            .kw_catch => "catch",
            .kw_orelse => "orelse",
            .kw_unreachable => "unreachable",
            .kw_yield => "yield",
            .kw_true => "true",
            .kw_false => "false",
            .kw_and => "and",
            .kw_or => "or",
            .kw_not => "not",
            .kw_self_val => "self",
            .kw_self_type => "Self",
            .lbrace => "{",
            .rbrace => "}",
            .lparen => "(",
            .rparen => ")",
            .lbracket => "[",
            .rbracket => "]",
            .semi => ";",
            .comma => ",",
            .colon => ":",
            .dot => ".",
            .dotdot => "..",
            .dotdoteq => "..=",
            .dotdotdot => "...",
            .fat_arrow => "=>",
            .at => "@",
            .question => "?",
            .underscore => "_",
            .colon_eq => ":=",
            .dollar => "$",
            .plus => "+",
            .minus => "-",
            .star => "*",
            .slash => "/",
            .percent => "%",
            .plus_percent => "+%",
            .minus_percent => "-%",
            .star_percent => "*%",
            .plus_pipe => "+|",
            .minus_pipe => "-|",
            .star_pipe => "*|",
            .eqeq => "==",
            .bang_eq => "!=",
            .lt => "<",
            .le => "<=",
            .gt => ">",
            .ge => ">=",
            .amp => "&",
            .pipe => "|",
            .pipepipe => "||",
            .caret => "^",
            .bang => "!",
            .tilde => "~",
            .shl => "<<",
            .shr => ">>",
            .eq => "=",
            .plus_eq => "+=",
            .minus_eq => "-=",
            .star_eq => "*=",
            .slash_eq => "/=",
            .percent_eq => "%=",
            .amp_eq => "&=",
            .pipe_eq => "|=",
            .caret_eq => "^=",
            .shl_eq => "<<=",
            .shr_eq => ">>=",
            .plus_percent_eq => "+%=",
            .minus_percent_eq => "-%=",
            .star_percent_eq => "*%=",
            .plus_pipe_eq => "+|=",
            .minus_pipe_eq => "-|=",
            .star_pipe_eq => "*|=",
            .prim_type,
            .ident,
            .type_ident,
            .const_ident,
            .int_lit,
            .float_lit,
            .string_lit,
            .char_lit,
            .byte_lit,
            .byte_string_lit,
            .fmt_string_lit,
            .invalid_token,
            .eof,
            => null,
        };
    }
};

/// 1-byte bit-packed flags attached to each `TokenRecord` for $O(1)$ trivia and recovery checks.
pub const TokenFlags = packed struct(u8) {
    /// `true` if at least one newline (`\n` or `\r\n`) precedes this token.
    has_leading_newline: bool = false,
    /// `true` if one or more leading `TriviaPiece` entries are attached to this token.
    has_leading_trivia_pieces: bool = false,
    /// `true` if one or more trailing `TriviaPiece` entries are attached to this token.
    has_trailing_trivia: bool = false,
    /// `true` if the lexer or parser synthesized this token during recovery (`byte_len == 0`).
    is_synthesized: bool = false,
    /// `true` if this token originated from macro or compile-time expansion.
    is_macro_expanded: bool = false,
    /// `true` if this token spans an unclosed literal or malformed byte sequence.
    has_lexer_error: bool = false,
    /// Reserved padding bits (`0`).
    reserved: u2 = 0,
};

/// 4-byte bit-packed handle indexing a token's leading and trailing `TriviaPiece` slices.
pub const PackedTriviaSpan = packed struct(u32) {
    /// Starting index into `TokenBuffer.trivia` (`0..16,777,215`).
    start_index: u24 = 0,
    /// Number of leading `TriviaPiece` items starting at `start_index` (`0..15`).
    leading_count: u4 = 0,
    /// Number of trailing `TriviaPiece` items starting at `start_index + leading_count` (`0..15`).
    trailing_count: u4 = 0,
};

/// Classification of whitespace, comment, and skipped-byte trivia spans.
pub const TriviaKind = enum(u8) {
    /// Contiguous ASCII space (`0x20`) characters.
    spaces = 0,
    /// Contiguous horizontal tab (`\t`) characters.
    tabs = 1,
    /// POSIX line feed (`\n`).
    newline_lf = 2,
    /// Windows carriage-return line-feed (`\r\n`).
    newline_crlf = 3,
    /// Regular single-line comment (`// …`).
    line_comment = 4,
    /// Outer item documentation comment (`/| …`).
    doc_comment = 5,
    /// Top-of-file module documentation comment (`/# …`).
    module_doc_comment = 6,
    /// Executable script interpreter shebang (`#!…`).
    shebang = 7,
    /// Malformed, retired, or unexpected source bytes preserved losslessly during recovery.
    skipped_unexpected = 8,

    /// Alias for `.doc_comment`.
    pub const doc_line_comment: TriviaKind = .doc_comment;
    /// Alias for `.module_doc_comment`.
    pub const mod_doc_comment: TriviaKind = .module_doc_comment;
    /// Alias for `.skipped_unexpected`.
    pub const malformed_bytes: TriviaKind = .skipped_unexpected;
};

/// Exact 8-byte trivia record (`extern struct`) referencing whitespace or comment bytes in source.
pub const TriviaPiece = extern struct {
    /// Syntactic kind of trivia piece.
    kind: TriviaKind,
    /// Optional bit-flags or column indentation metadata (`0` by default).
    flags: u8 = 0,
    /// Byte length of the trivia span in the source buffer.
    byte_len: u16,
    /// Starting byte offset of the trivia span in the source buffer.
    byte_offset: u32,
};

/// Exact 12-byte token record (`extern struct`, zero padding) decomposed into SoA arrays by `TokenBuffer`.
pub const TokenRecord = extern struct {
    /// Lexical classification of the token (`1` byte).
    kind: TokenKind,
    /// Bit-packed whitespace, synthesis, and error flags (`1` byte).
    flags: TokenFlags = .{},
    /// Byte length of the token lexeme in the source buffer (`0` for synthesized tokens).
    byte_len: u16,
    /// Starting byte offset of the token lexeme in the source buffer.
    byte_offset: u32,
    /// Packed reference to leading and trailing `TriviaPiece` slices (`4` bytes).
    trivia_span: PackedTriviaSpan = .{},
};

// ---------------- CST Node & Parse State Types ----------------

/// Concrete Syntax Tree (CST) node kind covering all CoreX surface grammar and recovery constructs.
pub const CstNodeKind = enum(u8) {
    /// Start bracket of a source file (`DR-12` Section 1.4).
    file_start = 0,
    /// End bracket of a source file (`source_file` root).
    file_end,
    /// File-top `@cfg(expr);` conditional compilation directive (`DR-30` `ADR-30A`).
    file_cfg_directive,
    /// Start of an `@attribute` annotation.
    attribute_start,
    /// Complete `@attribute` annotation node.
    attribute,
    /// Visibility modifier (`pub`, `pub(pkg)`, `pub(super)`).
    visibility_modifier,
    /// Import declaration introducer (`use`).
    use_introducer,
    /// Slash-separated module specifier inside `use` (`./`, `../`, `pkg/`, `cx/`, or `"url@ver"`).
    use_module_spec,
    /// Dot-projected symbol or enum-variant tree inside `use`.
    use_symbol_tree,
    /// Import path tree inside `use`.
    use_tree,
    /// Complete `use` declaration item.
    use_item,
    /// Complete inline `mod Name { … }` sub-module declaration item (`SW-047`).
    mod_item,
    /// Top-level `@compile_assert(…);` declaration item (`SW-031`).
    compile_assert_item,
    /// Constant declaration introducer (`const`).
    const_introducer,
    /// Complete `const` declaration item.
    const_item,
    /// Type alias introducer (`type`).
    type_alias_introducer,
    /// Complete `type` alias item.
    type_alias_item,
    /// Struct declaration introducer (`struct`).
    struct_introducer,
    /// Single field declaration inside a braced `struct` or `union`.
    struct_field,
    /// Single positional field declaration (`[attrs] [vis] Type`) inside a tuple `struct Name(…);`.
    tuple_struct_field,
    /// Complete `struct` declaration item.
    struct_item,
    /// Enum declaration introducer (`enum`).
    enum_introducer,
    /// Single variant declaration inside an `enum`.
    enum_variant,
    /// Complete `enum` declaration item.
    enum_item,
    /// Union declaration introducer (`union`).
    union_introducer,
    /// Complete `union` declaration item.
    union_item,
    /// Trait declaration introducer (`trait`).
    trait_introducer,
    /// Member declaration inside a `trait`.
    trait_member,
    /// Complete `trait` declaration item.
    trait_item,
    /// Implementation block introducer (`impl`).
    impl_introducer,
    /// Pipe-separated closed target type list (`T1 | T2 | …`) on an `impl` header (`DR-26` `ADR-26B`).
    impl_target_list,
    /// Member declaration inside an `impl` block.
    impl_member,
    /// Complete `impl` declaration item.
    impl_item,
    /// Bit-field declaration introducer (`bit_field`).
    bit_field_introducer,
    /// Single member declaration inside a `bit_field` item.
    bit_field_member,
    /// Complete `bit_field` declaration item.
    bit_field_item,
    /// Subscript declaration introducer (`subscript`).
    subscript_introducer,
    /// Accessor arm (`& => …` / `&mut => …` or braced `& { … }` / `&mut { … }`) inside a `subscript` item.
    subscript_arm,
    /// Complete `subscript` declaration item.
    subscript_item,
    /// Inline test block introducer (`test`).
    test_introducer,
    /// Complete `test "name" { … }` declaration item.
    test_item,
    /// Inline benchmark block introducer (`bench`).
    bench_introducer,
    /// Complete `bench "name" (b: &mut Bencher) { … }` declaration item.
    bench_item,
    /// Function declaration introducer (`fn`).
    fn_introducer,
    /// Opening delimiter of a parameter list.
    param_list_start,
    /// Single function parameter node.
    fn_param,
    /// Positional-only (`/`) or keyword-only (`*`) parameter zone separator.
    param_zone_sep,
    /// Variadic parameter (`...` or `args: ...T`).
    variadic_param,
    /// Complete function parameter list.
    param_list,
    /// Universal colon return-type annotation (`: Type`).
    return_type,
    /// Complete function signature header.
    fn_sig,
    /// Single-expression function body (`=> expr;`).
    fn_expr_body,
    /// Complete `fn` declaration item.
    fn_item,
    /// Opening bracket of generic type parameters.
    type_params_start,
    /// Single generic type parameter.
    type_param,
    /// Complete generic type parameter list.
    type_params,
    /// Introducer of a `where` constraint clause.
    where_clause_start,
    /// Single predicate inside a `where` clause.
    where_pred,
    /// Complete `where` constraint clause.
    where_clause,
    /// Opening bracket of generic type arguments.
    type_args_start,
    /// Associated type equality or bound item (`Item = Type` or `Item: ConstraintExpr`) inside `[TypeArgs]`.
    assoc_type_arg,
    /// Complete generic type argument list.
    type_args,
    /// Primitive type reference (`i32`, `u64`, `bool`, etc.).
    prim_type_node,
    /// Named user-defined or path type reference.
    named_type,
    /// Borrowed reference type (`&T` or `&mut T`).
    ref_type,
    /// Raw pointer type (`*T` or `*mut T`).
    ptr_type,
    /// Ownership or existential mode-qualified type (`own T` or `dyn Trait` / `dyn (A & B)`).
    mode_type,
    /// Fixed-size array `[T; N]` or slice `[T]` type.
    slice_or_array_type,
    /// Tuple type `(T1, T2)`.
    tuple_type,
    /// Function pointer type `fn(T): U`.
    fn_type,
    /// Postfix optional type `T?`.
    optional_type,
    /// Payload-first result type `T!E`.
    result_type,
    /// Reified compile-time `MetaTypeId` type (`@Type(expr)`).
    reified_type,
    /// Bit-field or backed-enum sub-width integer type specifier (`u8[7]`, `i16[6]`).
    bit_field_subwidth_type,
    /// Closure type (`|T|: U`).
    closure_type,
    /// Trait intersection bound (`TraitA & TraitB`).
    intersect_bound_type,
    /// Error-set or constraint union bound (`ErrA | ErrB`).
    union_bound_type,
    /// Opening brace `{` of a statement block.
    block_start,
    /// Complete `{ … }` block expression or body.
    block,
    /// Introducer of a local `let` or `var` binding.
    local_decl_introducer,
    /// Complete local variable declaration statement.
    local_decl_stmt,
    /// Introducer of a `defer` or `errdefer` statement.
    defer_introducer,
    /// Complete `defer` or `errdefer` statement.
    defer_stmt,
    /// Introducer of a `return` statement.
    return_introducer,
    /// Complete `return` statement.
    return_stmt,
    /// Subscript accessor `yield` statement (`yield expr;`).
    yield_stmt,
    /// Introducer of a `break` statement.
    break_introducer,
    /// Complete `break` statement.
    break_stmt,
    /// Complete `continue` statement.
    continue_stmt,
    /// Symmetric caret control-flow label (`^label`) at declaration or jump site.
    loop_label,
    /// Introducer of a `for` loop.
    for_introducer,
    /// Header range/iterator clause of a `for` loop.
    for_header,
    /// Complete `for` loop statement.
    for_stmt,
    /// Introducer of a `while` loop.
    while_introducer,
    /// Condition header of a `while` loop.
    while_header,
    /// Complete `while` loop statement.
    while_stmt,
    /// Introducer of an unconditional `loop`.
    loop_introducer,
    /// Complete unconditional `loop` expression.
    loop_expr,
    /// Assignment or compound-assignment statement.
    assign_stmt,
    /// Expression statement terminated by `;`.
    expr_stmt,
    /// Empty semicolon statement.
    empty_stmt,
    /// Wildcard `_` pattern.
    wildcard_pat,
    /// Constant literal pattern.
    literal_pat,
    /// Inclusive or exclusive range pattern.
    range_pat,
    /// Opening parenthesis of a tuple pattern.
    tuple_pat_start,
    /// Complete tuple pattern.
    tuple_pat,
    /// Identifier binding pattern.
    ident_pat,
    /// Enum variant destructuring pattern.
    variant_pat,
    /// Qualified path pattern.
    path_pat,
    /// Opening brace of a struct destructuring pattern.
    struct_pat_start,
    /// Single field pattern inside a struct pattern.
    field_pat,
    /// Complete struct destructuring pattern.
    struct_pat,
    /// Disjunctive `|` pattern.
    or_pat,
    /// Subpattern binding (`[var | & | &mut] ident := subpat`, formerly `ident @ subpat`).
    at_pat,
    /// Array or slice destructuring pattern (`[a, ..&rest, b]`).
    slice_pat,
    /// Scalar literal expression (`int`, `float`, `string`, `char`, `bool`).
    literal_expr,
    /// Receiver `self` value expression.
    self_expr,
    /// Contextual enum/union variant expression (`.Variant`).
    contextual_variant_expr,
    /// Opening parenthesis of a grouped or tuple expression.
    paren_expr_start,
    /// Complete parenthesized or tuple expression.
    tuple_or_paren_expr,
    /// Opening bracket of an array literal expression.
    array_expr_start,
    /// Complete array literal expression.
    array_expr,
    /// Opening delimiter of a closure expression.
    closure_start,
    /// Parameter declaration inside a closure header.
    closure_param,
    /// Complete closure expression.
    closure_expr,
    /// Introducer of an `if` expression.
    if_introducer,
    /// Condition expression of an `if` branch.
    if_cond,
    /// Parenthesized condition binding (`(x := expr)` / `(var x: T := expr)`).
    walrus_cond_expr,
    /// Complete `if` expression.
    if_expr,
    /// `else` or `else if` branch of an `if` expression.
    else_branch,
    /// Introducer of a `match` expression.
    match_introducer,
    /// Start of a single `match` arm.
    match_arm_start,
    /// Match arm guard clause (`where CondExpr`).
    match_guard,
    /// Complete `match` arm (`pattern [where cond] => expr`).
    match_arm,
    /// Complete `match` expression.
    match_expr,
    /// Unary prefix operator expression (`-x`, `~x`, `&x`, `not x`).
    prefix_expr,
    /// Binary infix operator expression (`lhs op rhs`).
    infix_expr,
    /// Postfix error propagation `?` expression.
    postfix_try_expr,
    /// Postfix `.await` expression.
    postfix_await_expr,
    /// Postfix pointer dereference `.*` expression.
    postfix_deref_expr,
    /// Field access (`expr.field`) or method call receiver expression.
    field_or_method_expr,
    /// Slice or array indexing expression (`expr[index]`).
    index_expr,
    /// Opening parenthesis of a function call argument list.
    call_args_start,
    /// Single argument inside a function call.
    call_arg,
    /// Complete function or method call expression.
    call_expr,
    /// Opening brace of a struct literal initializer.
    struct_lit_start,
    /// Single `field: value` initializer inside a struct literal.
    field_init,
    /// Complete struct literal expression.
    struct_lit_expr,
    /// View block expression.
    view_block_expr,
    /// Lexical context override or scoped resource expression (`with clause, … { … }`).
    with_expr,
    /// Single `context.<slot> = expr` binding clause inside `with`.
    context_binding,
    /// Single `[mut] [name [: Type] :=] expr` scoped resource clause inside `with`.
    with_resource_binding,
    /// Explicit modal type cast expression (`expr as Type`, `expr as% Type`, `expr as| Type`, `expr as? Type`).
    cast_expr,
    /// Expression-position diverging construct (`return`, `break`, `continue`, `for`, `while`).
    diverging_expr,
    /// Generic leaf token node in the lossless CST.
    token_leaf,
    /// Temporary pre-order placeholder node reserved while parsing a bracketed construct.
    placeholder,
    /// Leaf error recovery node wrapping an unexpected or skipped token.
    invalid_parse_leaf,
    /// Start marker of a bracketed syntax error recovery region.
    invalid_parse_start,
    /// Complete bracketed syntax error recovery subtree (`DR-12` Section 1.4).
    invalid_parse_subtree,
    /// Foreign ABI declaration block (`extern ["C"] { fn …; let …; var …; const …; }`).
    extern_block_item,
    /// Foreign static/global symbol declaration.
    extern_static_item,

    /// Alias for `.file_end` representing the root source file CST node.
    pub const source_file: CstNodeKind = .file_end;
    /// Alias for `.fn_item`.
    pub const fn_decl: CstNodeKind = .fn_item;
    /// Alias for `.struct_item`.
    pub const struct_decl: CstNodeKind = .struct_item;
    /// Alias for `.enum_item`.
    pub const enum_decl: CstNodeKind = .enum_item;
    /// Alias for `.trait_item`.
    pub const trait_decl: CstNodeKind = .trait_item;
    /// Alias for `.impl_item`.
    pub const impl_decl: CstNodeKind = .impl_item;
    /// Alias for `.local_decl_stmt`.
    pub const let_stmt: CstNodeKind = .local_decl_stmt;
    /// Alias for `.block`.
    pub const block_expr: CstNodeKind = .block;
    /// Alias for `.infix_expr`.
    pub const binary_expr: CstNodeKind = .infix_expr;
    /// Alias for `.prefix_expr`.
    pub const unary_expr: CstNodeKind = .prefix_expr;
    /// Alias for `.field_or_method_expr`.
    pub const field_expr: CstNodeKind = .field_or_method_expr;
    /// Alias for `.ident_pat`.
    pub const ident_expr: CstNodeKind = .ident_pat;
    /// Alias for `.at_pat` matching `AstTag.bind_sub_pat` (`DR-32` `ADR-32B`).
    pub const bind_sub_pat: CstNodeKind = .at_pat;
    /// Alias for `.named_type`.
    pub const type_ref: CstNodeKind = .named_type;
    /// Alias for `.fn_param`.
    pub const param: CstNodeKind = .fn_param;
    /// Alias for `.invalid_parse_subtree`.
    pub const error_recovery: CstNodeKind = .invalid_parse_subtree;

    /// Returns `true` if this CST node represents a declaration item or member that accepts `/|` outer docstrings (`DR-24` §2.2).
    pub fn isDocumentable(self: CstNodeKind) bool {
        return switch (self) {
            .mod_item,
            .const_item,
            .type_alias_item,
            .struct_item,
            .struct_field,
            .tuple_struct_field,
            .bit_field_item,
            .bit_field_member,
            .enum_item,
            .enum_variant,
            .union_item,
            .trait_item,
            .trait_member,
            .impl_item,
            .impl_member,
            .subscript_item,
            .fn_item,
            .extern_static_item,
            .extern_block_item,
            .test_item,
            .bench_item,
            => true,
            else => false,
        };
    }
};

/// 1-byte bit-packed flags attached to each `CstNodeRecord` (`DR-12` Section 1.4).
pub const CstNodeFlags = packed struct(u8) {
    /// `true` if this CST node or any child in its subtree contains a syntax error.
    has_error: bool = false,
    /// `true` if this node wraps a parser-synthesized or lexer-injected recovery token.
    is_missing_or_injected: bool = false,
    /// `true` if this node is a composite bracketed subtree with children.
    is_bracketed: bool = false,
    /// Small direct child count (`0..30`; `31` indicates variable arity walked via `subtree_size`).
    child_arity_small: u5 = 0,
};

/// 10-byte SoA CST node record (`1B kind + 1B flags + 4B token + 4B subtree_size`, zero padding in SoA).
pub const CstNodeRecord = struct {
    /// Syntactic classification of this CST node (`1` byte).
    kind: CstNodeKind,
    /// Bit-packed error, synthesis, and child arity flags (`1` byte).
    flags: CstNodeFlags = .{},
    /// Primary or anchor token associated with this CST node (`4` bytes).
    token: TokenIndex,
    /// Total number of CST nodes in this node's subtree including itself (`1` for leaves, `4` bytes).
    subtree_size: u32 = 1,
};

/// State tag for the explicit non-recursive parser state stack (`DR-12` Section 1.4).
pub const ParseStateKind = enum(u8) {
    /// Top-level file item loop.
    file_loop = 0,
    /// Top-level item introducer dispatch.
    item_dispatch,
    /// Top-level item completion handler.
    item_finish,
    /// Function signature state after parameter list.
    fn_sig_after_params,
    /// Function signature return type state.
    fn_sig_return_type,
    /// Function body block or extern semicolon state.
    fn_body_or_semi,
    /// Struct field declaration loop.
    struct_fields_loop,
    /// Enum variant declaration loop.
    enum_variants_loop,
    /// Trait member declaration loop.
    trait_members_loop,
    /// Impl block member declaration loop.
    impl_members_loop,
    /// Block statement loop (`{ stmt* }`).
    block_stmt_loop,
    /// Closing delimiter handler for a block.
    block_finish,
    /// Local binding state after pattern.
    local_decl_after_pat,
    /// Local binding state after optional `: Type`.
    local_decl_after_type,
    /// Local binding initializer expression state.
    local_decl_init,
    /// Local binding `else` diverging block state.
    local_decl_else_block,
    /// `if` expression state after condition.
    if_after_cond,
    /// `if` expression state after consequence block.
    if_after_then,
    /// `match` expression arm loop.
    match_arms_loop,
    /// `match` arm right-hand-side expression state.
    match_arm_rhs,
    /// Pratt operator-precedence expression loop.
    expr_pratt_loop,
    /// Unary prefix operator completion state.
    expr_prefix_finish,
    /// Function call argument list loop.
    call_args_loop,
    /// Struct literal field initializer loop.
    struct_lit_fields_loop,
    /// Type expression parsing state.
    type_parse,
    /// Pattern expression parsing state.
    pattern_parse,
    /// Parenthesized `( … )` group state.
    delimited_paren,
    /// Brace `{ … }` group state.
    delimited_brace,
    /// Bracket `[ … ]` group state.
    delimited_bracket,

    /// Alias for `.file_loop`.
    pub const root: ParseStateKind = .file_loop;
    /// Alias for `.item_dispatch`.
    pub const item_list: ParseStateKind = .item_dispatch;
    /// Alias for `.block_stmt_loop`.
    pub const stmt_list: ParseStateKind = .block_stmt_loop;
    /// Alias for `.expr_pratt_loop`.
    pub const expr_bp: ParseStateKind = .expr_pratt_loop;
    /// Alias for `.type_parse`.
    pub const type_annotation: ParseStateKind = .type_parse;
    /// Alias for `.pattern_parse`.
    pub const pattern: ParseStateKind = .pattern_parse;
};

/// Exact 8-byte explicit parser stack frame (`extern struct`, `512 * 8B = 4,096B` max stack).
pub const ParseState = extern struct {
    /// Active grammar production state (`1` byte).
    kind: ParseStateKind,
    /// Pratt minimum binding power (`0..30`) or mode bitmask (`1` byte).
    precedence_or_mode: u8 = 0,
    /// `true` if a syntax error occurred within this active production (`1` byte).
    has_error: bool = false,
    /// Recovery synchronization token set selector (`1` byte).
    recovery_sync_set: u8 = 0,
    /// Saved `CstNodeIndex` where this production's subtree started (`4` bytes).
    subtree_start: u32 = 0,
};

// ----------------------- AST Node Types -----------------------

/// Abstract Syntax Tree (AST) node discriminant tag, including fault-tolerant semantic hole variants.
pub const AstTag = enum(u8) {
    /// Root compilation unit node (`0`: `lhs = Extra(items_start)`, `rhs = Extra(items_len)`).
    root = 0,
    /// Top-of-file `@cfg(expr);` directive (`main_token = at_tok`, `lhs = Node(cfg_pred_expr)`, `rhs = .NONE`).
    file_cfg_decl,
    /// Header `use` import (`main_token = use_tok`, `lhs = Token(mod_alias_tok_or_none)`, `rhs = .NONE`;
    /// `ast_to_cst` maps to `.use_item` wrapping `.use_module_spec` and optional `.use_symbol_tree`).
    use_decl,
    /// File-local inline module declaration (`main_token = name_tok`, `lhs = Extra(items_start)`, `rhs = Extra(items_len)`).
    mod_decl,
    /// Compile-time constant declaration (`const`).
    const_decl,
    /// Type alias declaration (`type`).
    type_alias_decl,
    /// Struct type declaration (`struct`).
    /// Braced `struct Name { … }` or unit `struct Name;`: `lhs = Extra(fields_start), rhs = Extra(fields_len)` (`.NONE` when 0 fields).
    /// Tuple `struct Name(…);`: `lhs = Extra(start)` of `[field_count, T_0, …, T_{N-1}]`, `rhs = Token(lparen_tok)`.
    struct_decl,
    /// Enum type declaration (`enum`; `lhs = Node(backing_type)` when `: Int` or `: Int[W]` is present, else `.NONE`).
    enum_decl,
    /// Untagged or tagged union declaration (`union`).
    union_decl,
    /// Trait interface declaration (`trait`).
    trait_decl,
    /// Trait or inherent implementation block (`main_token = impl_tok`).
    /// Single-target inherent `impl T { members }`: `lhs = Node(T)`, `rhs = Extra(members_start)` (`.NONE` if 0 members).
    /// Single-target trait `impl Trait for T { members }` or multi-target `impl [Trait for] T1 | T2 | … { members }`:
    /// `lhs = Extra(extra_start)` of `[trait_node_or_none, target_count, target_0..target_{K-1}, member_0..member_{M-1}]`,
    /// `rhs = Extra(total_words)` where `total_words = 2 + target_count + member_count` (decode via `AstArena.getImplDeclView`).
    impl_decl,
    /// Hardware bit-field declaration (`bit_field`; `lhs = Node(backing_type)`, `rhs = Extra(members_start)`).
    bit_field_decl,
    /// Subscript declaration (`subscript`).
    subscript_decl,
    /// Inline test declaration (`test "name" { … }`).
    test_decl,
    /// Inline benchmark declaration (`bench "name" (b: &mut Bencher) { … }`).
    bench_decl,
    /// Function declaration (`fn`).
    fn_decl,
    /// Built-in primitive type node.
    prim_type,
    /// Named path type node.
    named_type,
    /// Generic parameterized type node (`Type[A, B]`).
    generic_type,
    /// Borrowed reference type node (`&T` / `&mut T`).
    ref_type,
    /// Raw pointer type node (`*T` / `*mut T`).
    ptr_type,
    /// Ownership or dynamic-existential mode type node (`own T` or `dyn Trait` / `dyn (A & B)`).
    mode_type,
    /// Fixed-length array type node (`[T; N]`).
    array_type,
    /// Dynamically sized slice type node (`[T]`).
    slice_type,
    /// Tuple type node (`(T1, T2)`).
    tuple_type,
    /// Function type node (`fn(T): U`).
    fn_type,
    /// Postfix optional type node (`T?`).
    optional_type,
    /// Payload-first result type node (`main_token = bang_tok`, `lhs = ok_node`, `rhs = err_node`).
    result_type,
    /// Associated type argument or inline projection predicate (`ADR-31B`):
    /// - `[TypeArgs]`: `main_token = eq_or_colon_tok`, `lhs = Token(assoc_name_tok)`, `rhs = Node(type_or_constraint)`.
    /// - `[TypeParams]`: `main_token = colon_tok`, `lhs = Node(subject_named_type)`, `rhs = Node(constraint_node)`.
    assoc_type_arg,
    /// Reified compile-time `MetaTypeId` type node (`@Type(expr)`: `main_token = at_tok`, `lhs = Node(id_expr)`, `rhs = .NONE`).
    reified_type,
    /// Bit-field or backed-enum sub-width integer specifier (`u8[7]`: `main_token = prim_tok`, `lhs = Node(prim_type)`, `rhs = Node(width_expr)`).
    bit_field_subwidth_type,
    /// Closure type node (`|T|: U`).
    closure_type,
    /// Error-set or constraint union bound type node (`ErrA | ErrB`).
    union_bound_type,
    /// Trait intersection bound type node (`TraitA & TraitB`).
    intersect_bound_type,
    /// Lexical statement block (`{ … }`).
    block,
    /// Local `let` or `var` variable declaration.
    local_var_decl,
    /// Scope-exit `defer` or `errdefer` statement.
    defer_stmt,
    /// Function `return` statement.
    return_stmt,
    /// Subscript accessor `yield` statement (`main_token = kw_yield`, `lhs = val_expr`, `rhs = .NONE`).
    yield_stmt,
    /// Loop `break` statement.
    break_stmt,
    /// Loop `continue` statement.
    continue_stmt,
    /// Iterator `for` loop statement.
    for_stmt,
    /// Conditional `while` loop statement.
    while_stmt,
    /// Unconditional `loop` expression.
    loop_expr,
    /// Variable or place assignment statement.
    assign_stmt,
    /// Integer literal expression.
    int_lit,
    /// Floating-point literal expression.
    float_lit,
    /// Plain or raw UTF-8 string literal expression (`"…"` / `r"…"` / `r#"…"#`).
    string_lit,
    /// Unicode scalar character literal expression.
    char_lit,
    /// Single ASCII byte literal expression (`b'x'`).
    byte_lit,
    /// ASCII byte string literal expression (`b"…"` / `br"…"` / `br#"…"#`).
    byte_string_lit,
    /// Interpolated format string literal expression (`f"…"` / `f#"…"#`).
    fmt_string_lit,
    /// Boolean literal expression (`true` / `false`).
    bool_lit,
    /// Receiver `self` value expression.
    self_val,
    /// Unqualified identifier expression.
    ident_expr,
    /// Multi-segment path expression (`a.b.c`).
    path_expr,
    /// Contextual enum variant literal (`.Variant`).
    contextual_variant,
    /// Unary prefix operation expression.
    unary_expr,
    /// Binary infix operation expression.
    binary_expr,
    /// Retired pipeline `|>` recovery expression (`E0264`).
    pipe_expr,
    /// Explicit modal cast (`lhs = Node(expr)`, `rhs = Node(target_type)`, `main_token = as_tok` or flush `.percent`/`.pipe`/`.question`).
    cast_expr,
    /// Postfix `?` error-propagation expression.
    try_expr,
    /// Postfix `.await` expression.
    await_expr,
    /// Postfix `.*` pointer dereference expression (`main_token = star_tok`, `lhs = ptr_expr`, `rhs = .NONE`).
    deref_expr,
    /// Struct/tuple field access (`lhs.field`).
    field_access,
    /// Method call expression (`receiver.method(args)`).
    method_call,
    /// Generic function call with explicit type arguments.
    generic_call,
    /// Standard function call expression (`callee(args)`).
    call_expr,
    /// Array or slice indexing expression (`base[index]`).
    index_expr,
    /// Struct value initializer expression.
    struct_lit,
    /// Tuple value initializer expression.
    tuple_lit,
    /// Array value initializer expression.
    array_lit,
    /// Anonymous closure expression.
    closure_expr,
    /// Conditional `if` / `else` expression.
    if_expr,
    /// Pattern-matching `match` expression.
    match_expr,
    /// Scoped `:=` binding (`main_token = colon_eq`, `lhs = ident_tok`, `rhs = extra[is_var, ty, init]`).
    walrus_expr,
    /// Pattern test `is` / `is not` (`main_token = kw_is` or `kw_not`, `lhs = scrutinee`, `rhs = pat_node`).
    is_expr,
    /// Range expression `..` / `..=` (`main_token = dotdot` or `dotdoteq`, `lhs = start_or_none`, `rhs = end_or_none`).
    range_expr,
    /// Bracket length sentinel `$` (`main_token = dollar`, `lhs = .NONE`, `rhs = .NONE`).
    dollar_expr,
    /// Implicit lexical `context` value expression (`main_token = kw_context`, `lhs = .NONE`, `rhs = .NONE`).
    context_expr,
    /// Diverging `unreachable` expression (`main_token = kw_unreachable`, `lhs = .NONE`, `rhs = .NONE`).
    unreachable_expr,
    /// Lexical `with` block (`main_token = kw_with`, `lhs = extra[count, (flags, tok, ty, val) × count]`, `rhs = body_block`).
    with_expr,
    /// Named call argument `label=expr` or punned `label=` (`main_token = label_ident_tok`,
    /// `lhs = val_expr`, `rhs = Token(sep_tok)`).
    named_arg,
    /// Wildcard `_` pattern.
    wildcard_pat,
    /// Variable binding pattern.
    bind_pat,
    /// Literal constant pattern.
    lit_pat,
    /// Enum variant destructuring pattern.
    variant_pat,
    /// Struct destructuring pattern.
    struct_pat,
    /// Tuple destructuring pattern.
    tuple_pat,
    /// Disjunctive `|` pattern.
    or_pat,
    /// Subpattern binding `[var | & | &mut] ident := subpat` (`main_token = ident_tok`,
    /// `lhs = Token(modifier_tok_or_none)`, `rhs = Node(sub_pat)`).
    bind_sub_pat,
    /// Slice, array, or repeat pattern `[…]` (`main_token = lbracket_tok`; `lhs = extra_start, rhs = extra_count`
    /// or repeat `lhs = Node(elem_pat), rhs = Node(len_node)`).
    slice_pat,
    /// Fault-tolerant top-level item hole membrane (`PLAN.md` Section 2.4 & `DR-12` Section 2.3).
    item_hole,
    /// Fault-tolerant statement hole membrane.
    stmt_hole,
    /// Fault-tolerant expression hole membrane (synthesizes `TypeId.err_ty`).
    expr_hole,
    /// Fault-tolerant type hole (`lhs = .NONE`), explicit `_` type hole (`lhs = Token(us_tok), rhs = .NONE`),
    /// or `[T; _]` / `[val; _]` / `[pat; _]` inferred length hole (`lhs = Token(us_tok), rhs = Token(semi_tok)`).
    type_hole,
    /// Fault-tolerant pattern hole membrane.
    pattern_hole,
    /// Incomplete member access (`expr.` at cursor) preserved for IDE completion.
    incomplete_member_access,
    /// Incomplete call (`callee(arg1, ` at cursor) preserved for IDE signature help.
    incomplete_call,
    /// Foreign ABI block (`main_token = kw_extern`; `lhs` = `ExtraIndex` of 4-word `ExternBlockHeader`
    /// `{ abi_tok, flags, attr_start, attr_len }` (`abi_tok == TokenIndex.none` when omitted, defaulting
    /// to `"C"`) followed at `lhs + 4` by member `NodeIndex` items (`fn_decl`, `extern_static_decl`,
    /// `const_decl`, `item_hole`); `rhs` = `.extra` total payload word count `4 + items_len`).
    extern_block_decl,
    /// Foreign global declaration (`extern { let X: T; var Y: U; }`: `main_token = name_tok`; `lhs = declared Type NodeIndex`;
    /// `rhs = ExtraIndex` of 5-word `ExternStaticExtra` `{ static_tok, abi_tok, flags, attr_start, attr_len }`).
    extern_static_decl,

    /// Alias for `.local_var_decl`.
    pub const var_decl: AstTag = .local_var_decl;
    /// Alias for `.for_stmt`.
    pub const for_loop: AstTag = .for_stmt;
    /// Alias for `.while_stmt`.
    pub const while_loop: AstTag = .while_stmt;
    /// Alias for `.ident_expr`.
    pub const ident: AstTag = .ident_expr;
    /// Alias for `.int_lit`.
    pub const int_literal: AstTag = .int_lit;
    /// Alias for `.float_lit`.
    pub const float_literal: AstTag = .float_lit;
    /// Alias for `.string_lit`.
    pub const string_literal: AstTag = .string_lit;
    /// Alias for `.bool_lit`.
    pub const bool_literal: AstTag = .bool_lit;
    /// Alias for `.named_type`.
    pub const type_named: AstTag = .named_type;
    /// Alias for `.ptr_type`.
    pub const type_ptr: AstTag = .ptr_type;
    /// Alias for `.slice_type`.
    pub const type_slice: AstTag = .slice_type;
    /// Alias for `.expr_hole`.
    pub const error_node: AstTag = .expr_hole;
};

/// 13-byte SoA / 16-byte AoS AST node (`1B tag + 4B main_token + 4B lhs + 4B rhs`, zero wasted columns).
pub const AstNode = struct {
    /// Syntactic construct or semantic hole tag (`1` byte in SoA).
    tag: AstTag,
    /// Primary anchor token index (`4` bytes).
    main_token: TokenIndex,
    /// Left-hand operand (`NodeIndex`, `TokenIndex`, or `ExtraIndex`, `4` bytes).
    lhs: PackedOperand = .{},
    /// Right-hand operand (`NodeIndex`, `TokenIndex`, or `ExtraIndex`, `4` bytes).
    rhs: PackedOperand = .{},
};

/// Zero-byte modal cast mode decoded directly from `AstNode.main_token`'s `TokenKind` (`DR-31` `ADR-31A`).
pub const CastMode = enum(u8) {
    /// Portable lossless widening (`x as T`, `main_token == .kw_as`).
    lossless = 0,
    /// Modular bit-truncating, same-width sign, or lossy float rounding (`x as% T`, `main_token == .percent`).
    trunc_wrap = 1,
    /// Clamping / saturating conversion (`x as| T`, `main_token == .pipe`).
    saturate = 2,
    /// Range- and discriminant-checked conversion returning `T?` (`x as? T`, `main_token == .question`).
    checked = 3,

    /// Classifies `kind` (`main_token` of `AstTag.cast_expr`) into its `CastMode` in $O(1)$ time.
    pub inline fn fromTokenKind(kind: TokenKind) CastMode {
        return switch (kind) {
            .percent => .trunc_wrap,
            .pipe => .saturate,
            .question => .checked,
            else => .lossless,
        };
    }

    /// Returns the canonical operator text (`"as"`, `"as%"`, `"as|"`, or `"as?"`) for this `CastMode`.
    pub inline fn asOpText(self: CastMode) []const u8 {
        return switch (self) {
            .lossless => "as",
            .trunc_wrap => "as%",
            .saturate => "as|",
            .checked => "as?",
        };
    }
};

/// Decoded 3-word member entry stored in `extra_data` on `bit_field` declarations (`DR-31` `ADR-31C`).
pub const BitFieldMemberAst = struct {
    /// Field identifier token, or `.underscore` for anonymous `_ : Width [= Val]` padding.
    name_or_underscore_tok: TokenIndex = .none,
    /// `BitFieldTypeSpec` AST node for named fields, or `WidthExpr` AST node for `_ : Width [= Val]` padding.
    type_or_width_node: NodeIndex = .none,
    /// Explicit `= ValExpr` AST node on anonymous padding (`NodeIndex.none` when omitted or on named fields).
    pad_val_node: NodeIndex = .none,

    /// Returns `true` when this member is an anonymous `_ : Width [= Val]` padding entry.
    pub inline fn isPadding(self: BitFieldMemberAst, tokens: *const TokenBuffer) bool {
        if (self.name_or_underscore_tok.isNone() or
            self.name_or_underscore_tok.asInt() >= tokens.countTokens())
        {
            return false;
        }
        return tokens.getToken(self.name_or_underscore_tok).kind == .underscore;
    }
};

/// Four-tier visibility encoding stored in `ExternBlockFlags` and `ExternStaticFlags` (`ADR-22E`).
pub const ExternVisibility = enum(u2) {
    /// Visible only within the defining module and its descendant submodules (`0`).
    private = 0,
    /// Visible within the immediate parent module and its descendants (`pub(super)`, `1`).
    pub_super = 1,
    /// Visible anywhere inside the defining package (`pub(pkg)`, `2`).
    pub_pkg = 2,
    /// Exported publicly across package boundaries (`pub`, `3`).
    public = 3,
};

/// Bit-packed 32-bit `flags` word stored in `ExternBlockHeader` (`AstTag.extern_block_decl`).
pub const ExternBlockFlags = packed struct(u32) {
    /// Attached outer visibility level on the `extern` block.
    visibility: ExternVisibility = .private,
    /// `true` if the `extern` block was explicitly prefixed with `unsafe`.
    is_unsafe: bool = false,
    /// Reserved zero padding (`0`).
    reserved: u29 = 0,
};

/// Decoded 4-word header stored at `lhs` (`extra_data[lhs .. lhs + 4]`) of `AstTag.extern_block_decl`.
pub const ExternBlockHeader = struct {
    /// Optional ABI string literal token (`TokenIndex.none` when omitted, defaulting to `"C"`).
    abi_tok: TokenIndex = .none,
    /// Visibility and `unsafe` qualifier flags on the enclosing `extern` block.
    flags: ExternBlockFlags = .{},
    /// Starting `CstNodeIndex` of attached outer `.attribute` nodes (`CstNodeIndex.none.asInt()` when `attr_len == 0`).
    attr_start: u32 = std.math.maxInt(u32),
    /// Count of attached outer `.attribute` CST nodes preceding the `extern` block.
    attr_len: u32 = 0,
};

/// Bit-packed 32-bit `flags` word stored in `ExternStaticExtra` (`AstTag.extern_static_decl`).
pub const ExternStaticFlags = packed struct(u32) {
    /// Visibility modifier attached directly to the `extern` `let` / `var` item.
    visibility: ExternVisibility = .private,
    /// `true` when declared as `var` (or recovered `static mut`).
    is_mut: bool = false,
    /// `true` when declared with `extern` (directly or inherited from an enclosing `extern` block).
    has_extern: bool = true,
    /// `true` when prefixed with `unsafe` (directly or inherited from an `unsafe extern` block).
    is_unsafe: bool = false,
    /// Reserved zero padding (`0`).
    reserved: u27 = 0,
};

/// Decoded 5-word payload stored at `rhs` (`extra_data[rhs .. rhs + 5]`) of `AstTag.extern_static_decl`.
pub const ExternStaticExtra = struct {
    /// Introducer token index (`let`, `var`, or recovered `static` identifier token).
    static_tok: TokenIndex,
    /// Optional ABI string literal token (`TokenIndex.none` when omitted, defaulting to `"C"`).
    abi_tok: TokenIndex = .none,
    /// Bit-packed visibility, mutability (`is_mut`), `has_extern`, and `is_unsafe` flags.
    flags: ExternStaticFlags = .{},
    /// Starting `CstNodeIndex` of attached `.attribute` nodes (`CstNodeIndex.none.asInt()` when `attr_len == 0`).
    attr_start: u32 = std.math.maxInt(u32),
    /// Count of attached `.attribute` CST nodes preceding the `extern` `let` / `var` item.
    attr_len: u32 = 0,
};

/// Decoded zero-allocation view over a single-target or multi-target `AstTag.impl_decl` node (`DR-26` `ADR-26B`).
pub const ImplDeclView = struct {
    /// Optional implemented `Trait` type node (`NodeIndex.none` for inherent `impl` blocks).
    trait_node: NodeIndex = .none,
    /// Direct target type node for single-target inherent `impl T` (`NodeIndex.none` when `extra_targets` is used).
    single_target: NodeIndex = .none,
    /// Contiguous target `Type` `NodeIndex` words (`[T_0, …, T_{K-1}]`) when `lhs.tag == .extra`.
    extra_targets: []const u32 = &.{},
    /// Contiguous member item `NodeIndex` words (`[member_0, …, member_{M-1}]`).
    members: []const u32 = &.{},

    /// Returns `true` when this `impl` implements a trait (`impl Trait for …`) rather than inherent methods.
    pub inline fn isTraitImpl(self: ImplDeclView) bool {
        return !self.trait_node.isNone();
    }

    /// Returns the number of target types (`K >= 1`) in this `impl` header (`0` on malformed recovery nodes).
    pub inline fn countTargets(self: ImplDeclView) usize {
        return if (!self.single_target.isNone()) 1 else self.extra_targets.len;
    }

    /// Returns the `index`-th target `Type` `NodeIndex` (`0 .. self.countTargets()`).
    pub inline fn getTarget(self: ImplDeclView, index: usize) NodeIndex {
        if (!self.single_target.isNone()) {
            std.debug.assert(index == 0);
            return self.single_target;
        }
        return NodeIndex.fromInt(self.extra_targets[index]);
    }
};

/// Discriminant of a `with` header clause (`SE-08` context slot vs. `Phase 11.4g` scoped resource).
pub const WithClauseKind = enum(u1) {
    /// Lexical context-slot override (`context.<slot> = expr`).
    context_slot = 0,
    /// Scoped RAII / `@linear` resource (`[mut] [name [: Type] :=] expr`).
    scoped_resource = 1,
};

/// Bit-packed 32-bit `flags` word stored at `word 0` of each 4-word `AstTag.with_expr` clause entry.
pub const WithClauseFlags = packed struct(u32) {
    /// Clause classification (`.context_slot` or `.scoped_resource`).
    kind: WithClauseKind,
    /// `true` when prefixed with `mut` (`with mut name := expr`).
    is_mut: bool = false,
    /// `true` when an explicit `name :=` or `_ :=` binding is present.
    has_binding: bool = false,
    /// `true` when the explicit binding token is `_`.
    is_wildcard: bool = false,
    /// Reserved zero padding (`0`).
    _reserved: u28 = 0,
};

// --------------------------------------- CONSTS ----------------------------------------

/// Number of leading `u32` header words (`[trait_node_or_none, target_count]`) in extended `AstTag.impl_decl` payloads.
pub const IMPL_EXTRA_HEADER_WORDS: usize = 2;
/// Number of leading `u32` header words before member `NodeIndex` items in `AstTag.extern_block_decl`.
pub const EXTERN_BLOCK_HEADER_WORDS: usize = 4;
/// Number of `u32` payload words stored at `rhs` in `AstTag.extern_static_decl`.
pub const EXTERN_STATIC_EXTRA_WORDS: usize = 5;
/// Number of `u32` words (`[name_or_underscore_tok, type_or_width_node, pad_val_node]`) per `bit_field` member.
pub const BIT_FIELD_MEMBER_EXTRA_WORDS: usize = 3;
/// Number of `u32` words (`[flags, name_or_slot_tok, type_node, val_node]`) per `AstTag.with_expr` clause.
pub const WITH_CLAUSE_EXTRA_WORDS: usize = 4;

/// Maximum number of lexical tokens allowed in a single source file (`4,194,304`, `E0104`).
pub const MAX_TOKENS_PER_FILE: usize = 4 * 1024 * 1024;
/// Maximum explicit parser state stack depth (`512` frames = `4,096` bytes, `E0203`).
pub const MAX_PARSE_DEPTH: usize = 512;
/// Maximum number of CST nodes allowed in a single `LosslessCstArena` (`8,388,608`).
pub const MAX_CST_NODES: usize = 8 * 1024 * 1024;
/// Maximum number of AST nodes allowed in a single `AstArena` (`8,388,608`).
pub const MAX_AST_NODES: usize = 8 * 1024 * 1024;
/// `TriviaPiece.flags` bit marking a slot that coalesced multiple adjacent trivia pieces (`> 15` slots).
pub const TRIVIA_FLAG_COALESCED: u8 = 0x01;

// -------------------------------------- INTERNALS --------------------------------------

/// Appends up to 15 `TriviaPiece` items from `pieces` into `dest`, coalescing overflow across all 15 slots.
fn appendTriviaSliceCoalesced(
    allocator: std.mem.Allocator,
    dest: *std.ArrayList(TriviaPiece),
    pieces: []const TriviaPiece,
) !u4 {
    if (pieces.len == 0) return 0;
    const max_slots: usize = std.math.maxInt(u4);
    const max_piece_bytes: usize = std.math.maxInt(u16);
    if (pieces.len <= max_slots) {
        try dest.appendSlice(allocator, pieces);
        return @intCast(pieces.len);
    }

    var slots: [max_slots]TriviaPiece = pieces[0..max_slots].*;
    for (pieces[max_slots..]) |extra_piece| {
        var remaining: usize = extra_piece.byte_len;
        while (remaining > 0) {
            const slot14_room: usize = max_piece_bytes - slots[max_slots - 1].byte_len;
            if (slot14_room > 0) {
                const added: u16 = @intCast(@min(remaining, slot14_room));
                slots[max_slots - 1].byte_len += added;
                slots[max_slots - 1].flags |= TRIVIA_FLAG_COALESCED;
                remaining -= added;
                continue;
            }
            // Ripple capacity from earlier under-full slots `0..14` toward slot 14:
            var has_transferred = false;
            var i: usize = 0;
            while (i + 1 < max_slots) : (i += 1) {
                const room_in_curr: usize = max_piece_bytes - slots[i].byte_len;
                if (room_in_curr == 0 or slots[i + 1].byte_len == 0) continue;
                const shift_bytes: u16 = @intCast(@min(room_in_curr, @as(usize, slots[i + 1].byte_len)));
                slots[i].byte_len += shift_bytes;
                slots[i].flags |= TRIVIA_FLAG_COALESCED;
                slots[i + 1].byte_offset += shift_bytes;
                slots[i + 1].byte_len -= shift_bytes;
                slots[i + 1].flags |= TRIVIA_FLAG_COALESCED;
                has_transferred = true;
            }
            if (!has_transferred) break;
        }
    }

    try dest.appendSlice(allocator, &slots);
    return std.math.maxInt(u4);
}

comptime {
    std.debug.assert(@typeInfo(TokenKind).@"enum".field_names.len == 123);
    std.debug.assert(@backingInt(TokenKind.kw_use) == 1);
    std.debug.assert(@backingInt(TokenKind.kw_as) == 2);
    std.debug.assert(@backingInt(TokenKind.kw_subscript) == 15);
    std.debug.assert(@backingInt(TokenKind.kw_where) == 18);
    std.debug.assert(@backingInt(TokenKind.kw_yield) == 41);
    std.debug.assert(@backingInt(TokenKind.kw_self_type) == 48);
    std.debug.assert(@backingInt(TokenKind.prim_type) == 49);
    std.debug.assert(@backingInt(TokenKind.byte_lit) == 57);
    std.debug.assert(@backingInt(TokenKind.byte_string_lit) == 58);
    std.debug.assert(@backingInt(TokenKind.fmt_string_lit) == 59);
    std.debug.assert(@backingInt(TokenKind.dotdotdot) == 72);
    std.debug.assert(@backingInt(TokenKind.fat_arrow) == 73);
    std.debug.assert(@backingInt(TokenKind.at) == 74);
    std.debug.assert(@backingInt(TokenKind.colon_eq) == 77);
    std.debug.assert(@backingInt(TokenKind.dollar) == 78);
    std.debug.assert(@backingInt(TokenKind.plus) == 79);
    std.debug.assert(@backingInt(TokenKind.shr) == 103);
    std.debug.assert(@backingInt(TokenKind.eq) == 104);
    std.debug.assert(@backingInt(TokenKind.shr_eq) == 114);
    std.debug.assert(@backingInt(TokenKind.plus_percent_eq) == 115);
    std.debug.assert(@backingInt(TokenKind.star_pipe_eq) == 120);
    std.debug.assert(@backingInt(TokenKind.invalid_token) == 121);
    std.debug.assert(@backingInt(TokenKind.eof) == 122);
    std.debug.assert(@typeInfo(TriviaKind).@"enum".field_names.len == 9);
    std.debug.assert(@typeInfo(CstNodeKind).@"enum".field_names.len == 161);
    std.debug.assert(@typeInfo(AstTag).@"enum".field_names.len == 101);
    std.debug.assert(@sizeOf(WithClauseFlags) == 4);
    std.debug.assert(@sizeOf(CastMode) == 1);
    std.debug.assert(@sizeOf(TokenKind) == 1);
    std.debug.assert(@sizeOf(TokenFlags) == 1);
    std.debug.assert(@sizeOf(PackedTriviaSpan) == 4);
    std.debug.assert(@sizeOf(TriviaKind) == 1);
    std.debug.assert(@sizeOf(TriviaPiece) == 8);
    std.debug.assert(@alignOf(TriviaPiece) == 4);
    std.debug.assert(@sizeOf(TokenRecord) == 12);
    std.debug.assert(@alignOf(TokenRecord) == 4);
    std.debug.assert(@sizeOf(CstNodeKind) == 1);
    std.debug.assert(@sizeOf(CstNodeFlags) == 1);
    std.debug.assert(@sizeOf(CstNodeKind) + @sizeOf(CstNodeFlags) + @sizeOf(TokenIndex) + @sizeOf(u32) == 10);
    std.debug.assert(@sizeOf(CstNodeRecord) == 12);
    std.debug.assert(@sizeOf(ParseStateKind) == 1);
    std.debug.assert(@sizeOf(ParseState) == 8);
    std.debug.assert(@alignOf(ParseState) == 4);
    std.debug.assert(@sizeOf(AstTag) == 1);
    std.debug.assert(@sizeOf(AstTag) + @sizeOf(TokenIndex) + @sizeOf(PackedOperand) + @sizeOf(PackedOperand) == 13);
    std.debug.assert(@sizeOf(AstNode) == 16);
    std.debug.assert(@alignOf(AstNode) == 4);
}

// ------------------------------------- PUBLIC API --------------------------------------

// ------------------------ Token Buffer ------------------------

/// Structure-of-Arrays (SoA) token stream and trivia table (`12` bytes/token + `8` bytes/trivia).
pub const TokenBuffer = struct {
    /// Backing allocator owning the SoA token columns and trivia array.
    allocator: std.mem.Allocator,
    /// SoA token columns (`kind`, `flags`, `byte_len`, `byte_offset`, `trivia_span`).
    tokens: std.MultiArrayList(TokenRecord) = .empty,
    /// Contiguous table of leading and trailing `TriviaPiece` records.
    trivia: std.ArrayList(TriviaPiece) = .empty,

    /// Initializes an empty `TokenBuffer` bound to `allocator`.
    pub fn init(allocator: std.mem.Allocator) TokenBuffer {
        return .{ .allocator = allocator };
    }

    /// Releases all SoA token columns and trivia storage.
    pub fn deinit(self: *TokenBuffer) void {
        self.tokens.deinit(self.allocator);
        self.trivia.deinit(self.allocator);
        self.* = undefined;
    }

    /// Appends a token alongside its leading and trailing `TriviaPiece` slices, enforcing `MAX_TOKENS_PER_FILE`.
    pub fn appendToken(
        self: *TokenBuffer,
        kind: TokenKind,
        flags: TokenFlags,
        byte_offset: u32,
        byte_len: u16,
        leading_trivia: []const TriviaPiece,
        trailing_trivia: []const TriviaPiece,
    ) !TokenIndex {
        if (self.tokens.len >= MAX_TOKENS_PER_FILE) return error.TokenLimitExceeded;
        const clamped_leading: usize = @min(leading_trivia.len, std.math.maxInt(u4));
        const clamped_trailing: usize = @min(trailing_trivia.len, std.math.maxInt(u4));
        if (self.trivia.items.len > std.math.maxInt(u24) - (clamped_leading + clamped_trailing)) {
            return error.TokenLimitExceeded;
        }

        const trivia_start: u24 = @intCast(self.trivia.items.len);
        errdefer self.trivia.shrinkRetainingCapacity(trivia_start);

        const leading_count = try appendTriviaSliceCoalesced(self.allocator, &self.trivia, leading_trivia);
        const trailing_count = try appendTriviaSliceCoalesced(self.allocator, &self.trivia, trailing_trivia);

        var merged_flags = flags;
        if (leading_count > 0) merged_flags.has_leading_trivia_pieces = true;
        if (trailing_count > 0) merged_flags.has_trailing_trivia = true;

        const token_index = TokenIndex.fromInt(@intCast(self.tokens.len));
        try self.tokens.append(self.allocator, .{
            .kind = kind,
            .flags = merged_flags,
            .byte_len = byte_len,
            .byte_offset = byte_offset,
            .trivia_span = .{
                .start_index = trivia_start,
                .leading_count = leading_count,
                .trailing_count = trailing_count,
            },
        });
        return token_index;
    }

    /// Appends a pre-built `TokenRecord` directly into the SoA buffer.
    pub fn appendTokenRecord(self: *TokenBuffer, record: TokenRecord) !TokenIndex {
        if (self.tokens.len >= MAX_TOKENS_PER_FILE) return error.TokenLimitExceeded;
        const token_index = TokenIndex.fromInt(@intCast(self.tokens.len));
        try self.tokens.append(self.allocator, record);
        return token_index;
    }

    /// Reconstructs the `TokenRecord` at `token_id` in $O(1)$ time.
    pub inline fn getToken(self: *const TokenBuffer, token_id: TokenIndex) TokenRecord {
        std.debug.assert(!token_id.isNone());
        return self.tokens.get(token_id.asInt());
    }

    /// Computes the exact 12-byte `Span` of `token_id` within `file_id`.
    pub inline fn getTokenSpan(self: *const TokenBuffer, file_id: FileId, token_id: TokenIndex) Span {
        const record = self.getToken(token_id);
        return Span.init(file_id, record.byte_offset, record.byte_offset + @as(u32, record.byte_len));
    }

    /// Returns the slice of leading `TriviaPiece` records attached to `token_id`.
    pub inline fn getLeadingTrivia(self: *const TokenBuffer, token_id: TokenIndex) []const TriviaPiece {
        const span_meta = self.tokens.items(.trivia_span)[token_id.asInt()];
        const start_idx: usize = span_meta.start_index;
        return self.trivia.items[start_idx .. start_idx + span_meta.leading_count];
    }

    /// Returns the slice of trailing `TriviaPiece` records attached to `token_id`.
    pub inline fn getTrailingTrivia(self: *const TokenBuffer, token_id: TokenIndex) []const TriviaPiece {
        const span_meta = self.tokens.items(.trivia_span)[token_id.asInt()];
        const start_idx: usize = @as(usize, span_meta.start_index) + span_meta.leading_count;
        return self.trivia.items[start_idx .. start_idx + span_meta.trailing_count];
    }

    /// Returns the total number of tokens stored in this `TokenBuffer`.
    pub inline fn countTokens(self: *const TokenBuffer) usize {
        return self.tokens.len;
    }
};

// --------------------- Lossless CST Arena ---------------------

/// Lossless Concrete Syntax Tree (CST) SoA arena (`10` bytes/node) with $O(1)$ subtree skipping.
pub const LosslessCstArena = struct {
    /// Backing allocator for the SoA CST columns and explicit parse stack.
    allocator: std.mem.Allocator,
    /// SoA CST node columns (`kind`, `flags`, `token`, `subtree_size`).
    nodes: std.MultiArrayList(CstNodeRecord) = .empty,
    /// Explicit non-recursive parser state stack bounded by `MAX_PARSE_DEPTH` (`512`).
    parse_stack: std.ArrayList(ParseState) = .empty,
    /// `true` if any node in the CST was marked with `flags.has_error`.
    has_parse_errors: bool = false,

    /// Initializes an empty `LosslessCstArena` bound to `allocator`.
    pub fn init(allocator: std.mem.Allocator) LosslessCstArena {
        return .{ .allocator = allocator };
    }

    /// Releases all CST node columns and parser stack storage.
    pub fn deinit(self: *LosslessCstArena) void {
        self.nodes.deinit(self.allocator);
        self.parse_stack.deinit(self.allocator);
        self.* = undefined;
    }

    /// Pushes `state` onto the explicit parser stack, returning `error.ParseDepthExceeded` past `MAX_PARSE_DEPTH`.
    pub fn pushParseState(self: *LosslessCstArena, state: ParseState) !void {
        if (self.parse_stack.items.len >= MAX_PARSE_DEPTH) return error.ParseDepthExceeded;
        try self.parse_stack.append(self.allocator, state);
    }

    /// Pops and returns the top `ParseState` from the explicit parser stack, or `null` if empty.
    pub fn popParseState(self: *LosslessCstArena) ?ParseState {
        return self.parse_stack.pop();
    }

    /// Starts a pre-order composite CST node, returning its `CstNodeIndex` for later `finishNode` patching.
    pub fn startNode(self: *LosslessCstArena, kind: CstNodeKind, token: TokenIndex) !CstNodeIndex {
        if (self.nodes.len >= MAX_CST_NODES) return error.CstNodeLimitExceeded;
        const node_id = CstNodeIndex.fromInt(@intCast(self.nodes.len));
        try self.nodes.append(self.allocator, .{
            .kind = kind,
            .flags = .{ .is_bracketed = true },
            .token = token,
            .subtree_size = 1,
        });
        return node_id;
    }

    /// Finishes the composite CST node at `node_id`, recording its exact pre-order `subtree_size`.
    pub fn finishNode(self: *LosslessCstArena, node_id: CstNodeIndex, flags: CstNodeFlags) void {
        const start_idx = node_id.asInt();
        std.debug.assert(start_idx < self.nodes.len);
        var merged_flags = flags;
        merged_flags.is_bracketed = true;
        if (merged_flags.has_error) self.has_parse_errors = true;

        self.nodes.items(.flags)[start_idx] = merged_flags;
        self.nodes.items(.subtree_size)[start_idx] = @intCast(self.nodes.len - start_idx);
    }

    /// Appends a single leaf CST node (`subtree_size = 1`), enforcing `MAX_CST_NODES`.
    pub fn appendLeafNode(
        self: *LosslessCstArena,
        kind: CstNodeKind,
        token: TokenIndex,
        flags: CstNodeFlags,
    ) !CstNodeIndex {
        if (self.nodes.len >= MAX_CST_NODES) return error.CstNodeLimitExceeded;
        if (flags.has_error) self.has_parse_errors = true;
        const node_id = CstNodeIndex.fromInt(@intCast(self.nodes.len));
        try self.nodes.append(self.allocator, .{
            .kind = kind,
            .flags = flags,
            .token = token,
            .subtree_size = 1,
        });
        return node_id;
    }

    /// Returns the `CstNodeRecord` at `node_id` in $O(1)$ time.
    pub inline fn getNode(self: *const LosslessCstArena, node_id: CstNodeIndex) CstNodeRecord {
        std.debug.assert(!node_id.isNone());
        return self.nodes.get(node_id.asInt());
    }

    /// Returns the total number of CST nodes currently stored in the arena.
    pub inline fn countNodes(self: *const LosslessCstArena) usize {
        return self.nodes.len;
    }

    /// Reconstructs the exact original UTF-8 source text from `token_buffer` and its trivia slices.
    pub fn reconstructSource(
        self: *const LosslessCstArena,
        allocator: std.mem.Allocator,
        original_source: []const u8,
        token_buffer: *const TokenBuffer,
    ) ![]u8 {
        _ = self;
        // [1] Compute total reconstructed byte length across all non-synthesized trivia and tokens:
        var total_bytes: usize = 0;
        const token_count = token_buffer.countTokens();
        var i: usize = 0;
        while (i < token_count) : (i += 1) {
            const token_id = TokenIndex.fromInt(@intCast(i));
            for (token_buffer.getLeadingTrivia(token_id)) |piece| {
                if (@as(usize, piece.byte_offset) + piece.byte_len > original_source.len) {
                    return error.OutOfBoundsTokenSpan;
                }
                total_bytes = try std.math.add(usize, total_bytes, piece.byte_len);
            }
            const record = token_buffer.getToken(token_id);
            if (!record.flags.is_synthesized) {
                if (@as(usize, record.byte_offset) + record.byte_len > original_source.len) {
                    return error.OutOfBoundsTokenSpan;
                }
                total_bytes = try std.math.add(usize, total_bytes, record.byte_len);
            }
            for (token_buffer.getTrailingTrivia(token_id)) |piece| {
                if (@as(usize, piece.byte_offset) + piece.byte_len > original_source.len) {
                    return error.OutOfBoundsTokenSpan;
                }
                total_bytes = try std.math.add(usize, total_bytes, piece.byte_len);
            }
        }

        // [2] Allocate output buffer once and copy each trivia/token slice in linear order:
        const output_buf = try allocator.alloc(u8, total_bytes);
        var write_cursor: usize = 0;
        i = 0;
        while (i < token_count) : (i += 1) {
            const token_id = TokenIndex.fromInt(@intCast(i));
            for (token_buffer.getLeadingTrivia(token_id)) |piece| {
                const start_off: usize = piece.byte_offset;
                @memcpy(
                    output_buf[write_cursor .. write_cursor + piece.byte_len],
                    original_source[start_off .. start_off + piece.byte_len],
                );
                write_cursor += piece.byte_len;
            }
            const record = token_buffer.getToken(token_id);
            if (!record.flags.is_synthesized and record.byte_len > 0) {
                const start_off: usize = record.byte_offset;
                @memcpy(
                    output_buf[write_cursor .. write_cursor + record.byte_len],
                    original_source[start_off .. start_off + record.byte_len],
                );
                write_cursor += record.byte_len;
            }
            for (token_buffer.getTrailingTrivia(token_id)) |piece| {
                const start_off: usize = piece.byte_offset;
                @memcpy(
                    output_buf[write_cursor .. write_cursor + piece.byte_len],
                    original_source[start_off .. start_off + piece.byte_len],
                );
                write_cursor += piece.byte_len;
            }
        }
        std.debug.assert(write_cursor == total_bytes);
        return output_buf;
    }
};

// ------------------------- AST Arena --------------------------

/// Lowered Structure-of-Arrays (SoA) Abstract Syntax Tree store (`13` bytes/node + `extra_data` trail).
pub const AstArena = struct {
    /// Backing allocator for the SoA node columns, `extra_data` trail, and `ast_to_cst` origin map.
    allocator: std.mem.Allocator,
    /// SoA AST node columns (`tag`, `main_token`, `lhs`, `rhs`).
    nodes: std.MultiArrayList(AstNode) = .empty,
    /// Contiguous `u32` trail storing variable-length child index lists and extended node payloads.
    extra_data: std.ArrayList(u32) = .empty,
    /// Dense side-table mapping each `NodeIndex` to its originating `CstNodeIndex` (`CstNodeIndex.none` if unmapped).
    ast_to_cst: std.ArrayList(CstNodeIndex) = .empty,

    /// Initializes an empty `AstArena` bound to `allocator`.
    pub fn init(allocator: std.mem.Allocator) AstArena {
        return .{ .allocator = allocator };
    }

    /// Releases all SoA AST columns, `extra_data` trail, and `ast_to_cst` mappings.
    pub fn deinit(self: *AstArena) void {
        self.nodes.deinit(self.allocator);
        self.extra_data.deinit(self.allocator);
        self.ast_to_cst.deinit(self.allocator);
        self.* = undefined;
    }

    /// Appends `node` to the SoA store with `.none` CST origin, enforcing `MAX_AST_NODES`.
    pub fn appendNode(self: *AstArena, node: AstNode) !NodeIndex {
        return self.appendNodeWithCst(node, .none);
    }

    /// Appends `node` and records its originating `cst_origin` handle in `ast_to_cst`.
    pub fn appendNodeWithCst(self: *AstArena, node: AstNode, cst_origin: CstNodeIndex) !NodeIndex {
        if (self.nodes.len >= MAX_AST_NODES) return error.AstNodeLimitExceeded;
        try self.nodes.ensureUnusedCapacity(self.allocator, 1);
        try self.ast_to_cst.ensureUnusedCapacity(self.allocator, 1);
        const node_id = NodeIndex.fromInt(@intCast(self.nodes.len));
        self.nodes.appendAssumeCapacity(node);
        self.ast_to_cst.appendAssumeCapacity(cst_origin);
        return node_id;
    }

    /// Retrieves the `AstNode` at `node_id` in $O(1)$ time.
    pub inline fn getNode(self: *const AstArena, node_id: NodeIndex) AstNode {
        std.debug.assert(!node_id.isNone());
        return self.nodes.get(node_id.asInt());
    }

    /// Returns the originating `CstNodeIndex` for `node_id`.
    pub inline fn getCstOrigin(self: *const AstArena, node_id: NodeIndex) CstNodeIndex {
        std.debug.assert(!node_id.isNone());
        return self.ast_to_cst.items[node_id.asInt()];
    }

    /// Appends `values` to `extra_data` and returns the starting `ExtraIndex`.
    pub fn appendExtraSlice(self: *AstArena, values: []const u32) !ExtraIndex {
        if (values.len > std.math.maxInt(u30) or
            self.extra_data.items.len > std.math.maxInt(u30) - values.len)
        {
            return error.OutOfMemory;
        }
        const start_extra = ExtraIndex.fromInt(@intCast(self.extra_data.items.len));
        try self.extra_data.appendSlice(self.allocator, values);
        return start_extra;
    }

    /// Returns a read-only slice of `slice_len` elements from `extra_data` starting at `start_extra`.
    pub inline fn getExtraSlice(self: *const AstArena, start_extra: ExtraIndex, slice_len: usize) []const u32 {
        std.debug.assert(!start_extra.isNone());
        const start_idx: usize = start_extra.asInt();
        return self.extra_data.items[start_idx .. start_idx + slice_len];
    }

    /// Returns the total number of AST nodes stored in this `AstArena`.
    pub inline fn countNodes(self: *const AstArena) usize {
        return self.nodes.len;
    }

    /// Decodes the zero-byte `CastMode` of an `AstTag.cast_expr` node from `main_token` (`DR-31` `ADR-31A`).
    pub inline fn getCastMode(
        self: *const AstArena,
        tokens: *const TokenBuffer,
        node_id: NodeIndex,
    ) CastMode {
        const node = self.getNode(node_id);
        std.debug.assert(node.tag == .cast_expr);
        if (node.main_token.isNone() or node.main_token.asInt() >= tokens.countTokens()) {
            return .lossless;
        }
        return CastMode.fromTokenKind(tokens.getToken(node.main_token).kind);
    }

    /// Returns the `.kw_as` `TokenIndex` of an `AstTag.cast_expr` node (`main_token` for `as`, preceding `as` for `as%`/`as|`/`as?`).
    pub inline fn getCastAsToken(
        self: *const AstArena,
        tokens: *const TokenBuffer,
        node_id: NodeIndex,
    ) TokenIndex {
        const node = self.getNode(node_id);
        std.debug.assert(node.tag == .cast_expr);
        if (node.main_token.isNone() or node.main_token.asInt() >= tokens.countTokens()) {
            return node.main_token;
        }
        if (tokens.getToken(node.main_token).kind == .kw_as) {
            return node.main_token;
        }
        var idx = node.main_token.asInt();
        while (idx > 0) {
            idx -= 1;
            const cand_tok = TokenIndex.fromInt(idx);
            const rec = tokens.getToken(cand_tok);
            if (rec.kind == .kw_as) return cand_tok;
            if (!rec.flags.is_synthesized) break;
        }
        return TokenIndex.fromInt(node.main_token.asInt() -| 1);
    }

    /// Returns `true` when `node_id` is a tuple-struct declaration (`struct Name(…);` with `rhs = Token(lparen_tok)`).
    pub inline fn isTupleStructDecl(self: *const AstArena, node_id: NodeIndex) bool {
        const node = self.getNode(node_id);
        return node.tag == .struct_decl and node.rhs.tag == .token;
    }

    /// Returns the contiguous `[]const u32` field `Type` `NodeIndex` slice of a braced or tuple `AstTag.struct_decl`.
    pub inline fn getStructFieldTypeNodes(self: *const AstArena, node_id: NodeIndex) []const u32 {
        const node = self.getNode(node_id);
        std.debug.assert(node.tag == .struct_decl);
        const extra_len = self.extra_data.items.len;
        if (node.lhs.tag == .extra and node.rhs.tag == .extra) {
            const start_idx: usize = node.lhs.payload;
            const end_idx: usize = @min(start_idx +| @as(usize, node.rhs.payload), extra_len);
            return if (start_idx <= end_idx) self.extra_data.items[start_idx..end_idx] else &.{};
        }
        if (node.lhs.tag == .extra and node.rhs.tag == .token) {
            const header_idx: usize = node.lhs.payload;
            if (header_idx >= extra_len) return &.{};
            const field_count: usize = self.extra_data.items[header_idx];
            const start_idx = header_idx + 1;
            const end_idx = @min(start_idx +| field_count, extra_len);
            return if (start_idx <= end_idx) self.extra_data.items[start_idx..end_idx] else &.{};
        }
        return &.{};
    }

    /// Returns the number of member entries (`named` + `_ : W [= Val]` padding) stored on a `bit_field` AST node.
    pub inline fn getBitFieldMemberCount(self: *const AstArena, node_id: NodeIndex) usize {
        const node = self.getNode(node_id);
        std.debug.assert(node.tag == .struct_decl or node.tag == .bit_field_decl);
        if (node.lhs.tag != .node or node.rhs.tag != .extra) return 0;
        const header_idx: usize = node.rhs.payload;
        if (header_idx >= self.extra_data.items.len) return 0;
        return self.extra_data.items[header_idx];
    }

    /// Decodes the `member_idx`-th `BitFieldMemberAst` entry stored on a `bit_field` AST node.
    pub inline fn getBitFieldMember(
        self: *const AstArena,
        node_id: NodeIndex,
        member_idx: usize,
    ) BitFieldMemberAst {
        const node = self.getNode(node_id);
        std.debug.assert(node.tag == .struct_decl or node.tag == .bit_field_decl);
        if (node.lhs.tag != .node or node.rhs.tag != .extra) return .{};
        const header_idx: usize = node.rhs.payload;
        const extra_len = self.extra_data.items.len;
        if (header_idx >= extra_len) return .{};
        const count: usize = self.extra_data.items[header_idx];
        if (member_idx >= count) return .{};
        const entry_idx = header_idx + 1 + (member_idx * BIT_FIELD_MEMBER_EXTRA_WORDS);
        if (entry_idx + BIT_FIELD_MEMBER_EXTRA_WORDS > extra_len) return .{};
        return .{
            .name_or_underscore_tok = TokenIndex.fromInt(self.extra_data.items[entry_idx]),
            .type_or_width_node = NodeIndex.fromInt(self.extra_data.items[entry_idx + 1]),
            .pad_val_node = NodeIndex.fromInt(self.extra_data.items[entry_idx + 2]),
        };
    }

    /// Decodes the 4-word `ExternBlockHeader` stored on an `AstTag.extern_block_decl` node.
    pub inline fn getExternBlockHeader(self: *const AstArena, node_id: NodeIndex) ExternBlockHeader {
        const node = self.getNode(node_id);
        std.debug.assert(node.tag == .extern_block_decl);
        if (node.lhs.tag != .extra) return .{};
        const words = self.getExtraSlice(ExtraIndex.fromInt(node.lhs.payload), EXTERN_BLOCK_HEADER_WORDS);
        return .{
            .abi_tok = TokenIndex.fromInt(words[0]),
            .flags = @bitCast(words[1]),
            .attr_start = words[2],
            .attr_len = words[3],
        };
    }

    /// Returns the contiguous `[]const u32` member `NodeIndex` slice of an `AstTag.extern_block_decl` node.
    pub inline fn getExternBlockItems(self: *const AstArena, node_id: NodeIndex) []const u32 {
        const node = self.getNode(node_id);
        std.debug.assert(node.tag == .extern_block_decl);
        if (node.lhs.tag != .extra or node.rhs.tag != .extra) return &.{};
        if (node.rhs.payload <= EXTERN_BLOCK_HEADER_WORDS) return &.{};
        const items_start: usize = @as(usize, node.lhs.payload) + EXTERN_BLOCK_HEADER_WORDS;
        const items_len: usize = @as(usize, node.rhs.payload) - EXTERN_BLOCK_HEADER_WORDS;
        return self.extra_data.items[items_start .. items_start + items_len];
    }

    /// Decodes the 5-word `ExternStaticExtra` payload stored on an `AstTag.extern_static_decl` node.
    pub inline fn getExternStaticExtra(self: *const AstArena, node_id: NodeIndex) ExternStaticExtra {
        const node = self.getNode(node_id);
        std.debug.assert(node.tag == .extern_static_decl and node.rhs.tag == .extra);
        const words = self.getExtraSlice(ExtraIndex.fromInt(node.rhs.payload), EXTERN_STATIC_EXTRA_WORDS);
        return .{
            .static_tok = TokenIndex.fromInt(words[0]),
            .abi_tok = TokenIndex.fromInt(words[1]),
            .flags = @bitCast(words[2]),
            .attr_start = words[3],
            .attr_len = words[4],
        };
    }

    /// Returns `true` when `node_id` is a call-site punned keyword argument (`key=`) whose synthesized
    /// `ident_expr` value shares `main_token` with the `named_arg` key token.
    pub fn isPunnedNamedArg(self: *const AstArena, node_id: NodeIndex) bool {
        if (node_id.isNone() or node_id.asInt() >= self.countNodes()) return false;
        const node = self.getNode(node_id);
        if (node.tag != .named_arg or node.lhs.tag != .node) return false;
        const val_id = NodeIndex.fromInt(node.lhs.payload);
        if (val_id.isNone() or val_id.asInt() >= self.countNodes()) return false;
        const val_node = self.getNode(val_id);
        return val_node.tag == .ident_expr and val_node.main_token.asInt() == node.main_token.asInt();
    }

    /// Returns `true` when `node_id` is a fault-tolerant error `type_hole` (`lhs.tag == .none`).
    pub fn isErrorTypeHole(self: *const AstArena, node_id: NodeIndex) bool {
        if (node_id.isNone() or node_id.asInt() >= self.countNodes()) return false;
        const node = self.getNode(node_id);
        return node.tag == .type_hole and node.lhs.tag == .none;
    }

    /// Returns `true` when `node_id` is an explicit `_` type placeholder (`lhs = Token(us_tok), rhs = .NONE`).
    pub fn isExplicitTypeHole(self: *const AstArena, node_id: NodeIndex) bool {
        if (node_id.isNone() or node_id.asInt() >= self.countNodes()) return false;
        const node = self.getNode(node_id);
        return node.tag == .type_hole and node.lhs.tag == .token and node.rhs.tag == .none;
    }

    /// Returns `true` when `node_id` is an inferred `_` array length hole in `[T; _]`, `[val; _]`, or `[pat; _]`
    /// (`lhs = Token(us_tok), rhs = Token(semi_tok)`).
    pub fn isArrayInferLenHole(self: *const AstArena, node_id: NodeIndex) bool {
        if (node_id.isNone() or node_id.asInt() >= self.countNodes()) return false;
        const node = self.getNode(node_id);
        return node.tag == .type_hole and node.lhs.tag == .token and node.rhs.tag == .token;
    }

    /// Returns `true` when `node_id` is a fixed-count repeat pattern `[pat; N]` or `[pat; _]`
    /// (`tag == .slice_pat`, `lhs = Node(elem_pat)`, `rhs = Node(len_node)`).
    pub fn isRepeatSlicePat(self: *const AstArena, node_id: NodeIndex) bool {
        if (node_id.isNone() or node_id.asInt() >= self.countNodes()) return false;
        const node = self.getNode(node_id);
        return node.tag == .slice_pat and node.lhs.tag == .node and node.rhs.tag == .node;
    }

    /// Decodes single-target inherent, single-target trait, or multi-target `AstTag.impl_decl` payloads.
    pub fn getImplDeclView(
        self: *const AstArena,
        node_id: NodeIndex,
        opt_extra_ends: ?[]const u32,
    ) ImplDeclView {
        const node = self.getNode(node_id);
        std.debug.assert(node.tag == .impl_decl);
        const extra_len = self.extra_data.items.len;

        if (node.lhs.tag == .extra and node.rhs.tag == .extra) {
            const start_pos: usize = node.lhs.payload;
            const end_pos: usize = @min(start_pos +| @as(usize, node.rhs.payload), extra_len);
            if (start_pos + IMPL_EXTRA_HEADER_WORDS > end_pos) return .{};
            const trait_raw = self.extra_data.items[start_pos];
            const target_count: usize = self.extra_data.items[start_pos + 1];
            const targets_start = start_pos + IMPL_EXTRA_HEADER_WORDS;
            const targets_end = @min(targets_start +| target_count, end_pos);
            return .{
                .trait_node = NodeIndex.fromInt(trait_raw),
                .extra_targets = self.extra_data.items[targets_start..targets_end],
                .members = self.extra_data.items[targets_end..end_pos],
            };
        }

        const single_target: NodeIndex = if (node.lhs.tag == .node)
            NodeIndex.fromInt(node.lhs.payload)
        else
            .none;
        if (node.rhs.tag != .extra) {
            return .{ .single_target = single_target };
        }
        const members_start: usize = node.rhs.payload;
        if (members_start >= extra_len) {
            return .{ .single_target = single_target };
        }
        if (opt_extra_ends) |extra_ends| {
            if (node_id.asInt() < extra_ends.len) {
                const members_end = @min(@as(usize, extra_ends[node_id.asInt()]), extra_len);
                if (members_start < members_end) {
                    return .{
                        .single_target = single_target,
                        .members = self.extra_data.items[members_start..members_end],
                    };
                }
                return .{ .single_target = single_target };
            }
        }
        var best_end: usize = extra_len;
        const total_nodes = self.countNodes();
        for (0..total_nodes) |cand_idx| {
            const cand_node = self.getNode(NodeIndex.fromInt(@intCast(cand_idx)));
            if (cand_node.lhs.tag == .extra and cand_node.rhs.tag == .extra) {
                const s_pos: usize = cand_node.lhs.payload;
                const e_pos: usize = s_pos +| @as(usize, cand_node.rhs.payload);
                if (cand_node.rhs.payload > 0 and s_pos > members_start and s_pos < best_end) best_end = s_pos;
                if (e_pos > members_start and e_pos < best_end) best_end = e_pos;
            } else if (cand_node.lhs.tag == .extra) {
                const s_pos: usize = cand_node.lhs.payload;
                if (s_pos > members_start and s_pos < best_end) best_end = s_pos;
            } else if (cand_node.rhs.tag == .extra) {
                const s_pos: usize = cand_node.rhs.payload;
                if (s_pos > members_start and s_pos < best_end) best_end = s_pos;
            }
        }
        return .{
            .single_target = single_target,
            .members = self.extra_data.items[members_start..best_end],
        };
    }
};

/// Canonical alias for `AstArena` (`DR-01` Section 4.1).
pub const AstStore = AstArena;

/// Computes the $O(N)$ exclusive `extra_data` end index for every AST node in `ast`, handling out-of-order
/// slice allocations such as `NodeIndex.root` (`0`) whose top-level item list is appended at parse end.
pub fn computeAstNodeExtraEnds(allocator: std.mem.Allocator, ast: *const AstArena) ![]u32 {
    const ast_len = ast.countNodes();
    const extra_end_table = try allocator.alloc(u32, ast_len);
    errdefer allocator.free(extra_end_table);
    if (ast_len == 0) return extra_end_table;

    const extra_len = ast.extra_data.items.len;
    if (extra_len == 0) {
        @memset(extra_end_table, 0);
        return extra_end_table;
    }

    const has_slice_start = try allocator.alloc(bool, extra_len);
    defer allocator.free(has_slice_start);
    @memset(has_slice_start, false);

    const end_for_start = try allocator.alloc(u32, extra_len);
    defer allocator.free(end_for_start);

    for (0..ast_len) |node_idx| {
        const node = ast.getNode(NodeIndex.fromInt(@intCast(node_idx)));
        if (node.lhs.tag == .extra and node.rhs.tag == .extra) {
            const start_pos: usize = node.lhs.payload;
            const end_pos: usize = start_pos +| @as(usize, node.rhs.payload);
            if (start_pos < extra_len and node.rhs.payload > 0) has_slice_start[start_pos] = true;
            if (end_pos < extra_len) has_slice_start[end_pos] = true;
        } else if (node.lhs.tag == .extra) {
            if (node.lhs.payload < extra_len) {
                has_slice_start[node.lhs.payload] = true;
                if (node.tag == .struct_decl and node.rhs.tag == .token) {
                    const count: usize = ast.extra_data.items[node.lhs.payload];
                    const tuple_end: usize = @as(usize, node.lhs.payload) +| 1 +| count;
                    if (tuple_end < extra_len) has_slice_start[tuple_end] = true;
                } else if (node.tag == .with_expr) {
                    const count: usize = ast.extra_data.items[node.lhs.payload];
                    const with_end: usize = @as(usize, node.lhs.payload) +| 1 +| (count *| WITH_CLAUSE_EXTRA_WORDS);
                    if (with_end < extra_len) has_slice_start[with_end] = true;
                }
            }
        } else if (node.rhs.tag == .extra) {
            if (node.rhs.payload < extra_len) {
                has_slice_start[node.rhs.payload] = true;
                if (node.tag == .extern_static_decl) {
                    const static_end: usize = @as(usize, node.rhs.payload) + EXTERN_STATIC_EXTRA_WORDS;
                    if (static_end < extra_len) has_slice_start[static_end] = true;
                } else if ((node.tag == .struct_decl or node.tag == .bit_field_decl) and node.lhs.tag == .node) {
                    const count: usize = ast.extra_data.items[node.rhs.payload];
                    const bf_end: usize = @as(usize, node.rhs.payload) +| 1 +| (count *| BIT_FIELD_MEMBER_EXTRA_WORDS);
                    if (bf_end < extra_len) has_slice_start[bf_end] = true;
                } else if (node.tag == .walrus_expr) {
                    const walrus_end: usize = @as(usize, node.rhs.payload) + 3;
                    if (walrus_end < extra_len) has_slice_start[walrus_end] = true;
                }
            }
        }
    }

    var next_boundary: u32 = @intCast(extra_len);
    var pos: usize = extra_len;
    while (pos > 0) {
        pos -= 1;
        if (has_slice_start[pos]) {
            end_for_start[pos] = next_boundary;
            next_boundary = @intCast(pos);
        }
    }

    for (0..ast_len) |node_idx| {
        const node = ast.getNode(NodeIndex.fromInt(@intCast(node_idx)));
        if (node.lhs.tag == .extra and node.rhs.tag == .extra) {
            extra_end_table[node_idx] = node.lhs.payload +| node.rhs.payload;
        } else if (node.lhs.tag == .extra) {
            if (node.tag == .struct_decl and node.rhs.tag == .token and node.lhs.payload < extra_len) {
                const count: usize = ast.extra_data.items[node.lhs.payload];
                extra_end_table[node_idx] = @intCast(@min(@as(usize, node.lhs.payload) +| 1 +| count, extra_len));
            } else if (node.tag == .with_expr and node.lhs.payload < extra_len) {
                const count: usize = ast.extra_data.items[node.lhs.payload];
                extra_end_table[node_idx] = @intCast(@min(
                    @as(usize, node.lhs.payload) +| 1 +| (count *| WITH_CLAUSE_EXTRA_WORDS),
                    extra_len,
                ));
            } else {
                extra_end_table[node_idx] = if (node.lhs.payload < extra_len)
                    end_for_start[node.lhs.payload]
                else
                    @intCast(extra_len);
            }
        } else if (node.rhs.tag == .extra) {
            if (node.tag == .extern_static_decl and node.rhs.payload < extra_len) {
                extra_end_table[node_idx] = @intCast(@min(@as(usize, node.rhs.payload) + EXTERN_STATIC_EXTRA_WORDS, extra_len));
            } else if ((node.tag == .struct_decl or node.tag == .bit_field_decl) and
                node.lhs.tag == .node and node.rhs.payload < extra_len)
            {
                const count: usize = ast.extra_data.items[node.rhs.payload];
                extra_end_table[node_idx] = @intCast(@min(
                    @as(usize, node.rhs.payload) +| 1 +| (count *| BIT_FIELD_MEMBER_EXTRA_WORDS),
                    extra_len,
                ));
            } else if (node.tag == .walrus_expr and node.rhs.payload < extra_len) {
                extra_end_table[node_idx] = @intCast(@min(@as(usize, node.rhs.payload) + 3, extra_len));
            } else {
                extra_end_table[node_idx] = if (node.rhs.payload < extra_len)
                    end_for_start[node.rhs.payload]
                else
                    @intCast(extra_len);
            }
        } else {
            extra_end_table[node_idx] = 0;
        }
    }
    return extra_end_table;
}

/// Computes the $O(N)$ inverse `CstNodeIndex -> NodeIndex` lookup table for `ast`.
pub fn computeCstToAstMap(
    allocator: std.mem.Allocator,
    cst_node_count: usize,
    ast: *const AstArena,
) ![]NodeIndex {
    const cst_map = try allocator.alloc(NodeIndex, cst_node_count);
    errdefer allocator.free(cst_map);
    @memset(cst_map, .none);

    for (ast.ast_to_cst.items, 0..) |cst_origin, ast_idx| {
        if (!cst_origin.isNone() and cst_origin.asInt() < cst_node_count) {
            cst_map[cst_origin.asInt()] = NodeIndex.fromInt(@intCast(ast_idx));
        }
    }
    return cst_map;
}

// ------------------------- Unit Tests -------------------------

test "test_token_buffer_trivia_and_lossless_cst_reconstruction" {
    const source_code = "fn main() {\n    return 0;\n}\n";
    var token_buf = TokenBuffer.init(std.testing.allocator);
    defer token_buf.deinit();

    // Tokenize a small fragment with trivia pieces covering the entire `source_code`:
    const tok_fn = try token_buf.appendToken(.kw_fn, .{}, 0, 2, &.{}, &.{
        .{ .kind = .spaces, .byte_offset = 2, .byte_len = 1 },
    });
    const tok_main = try token_buf.appendToken(.ident, .{}, 3, 4, &.{}, &.{});
    const tok_lparen = try token_buf.appendToken(.lparen, .{}, 7, 1, &.{}, &.{});
    const tok_rparen = try token_buf.appendToken(.rparen, .{}, 8, 1, &.{}, &.{
        .{ .kind = .spaces, .byte_offset = 9, .byte_len = 1 },
    });
    const tok_lbrace = try token_buf.appendToken(.lbrace, .{}, 10, 1, &.{}, &.{
        .{ .kind = .newline_lf, .byte_offset = 11, .byte_len = 1 },
    });
    const tok_return = try token_buf.appendToken(
        .kw_return,
        .{ .has_leading_newline = true },
        16,
        6,
        &.{.{ .kind = .spaces, .byte_offset = 12, .byte_len = 4 }},
        &.{.{ .kind = .spaces, .byte_offset = 22, .byte_len = 1 }},
    );
    const tok_zero = try token_buf.appendToken(.int_lit, .{}, 23, 1, &.{}, &.{});
    const tok_semi = try token_buf.appendToken(.semi, .{}, 24, 1, &.{}, &.{
        .{ .kind = .newline_lf, .byte_offset = 25, .byte_len = 1 },
    });
    const tok_rbrace = try token_buf.appendToken(
        .rbrace,
        .{ .has_leading_newline = true },
        26,
        1,
        &.{},
        &.{.{ .kind = .newline_lf, .byte_offset = 27, .byte_len = 1 }},
    );
    // Synthesized recovery token (`byte_len == 0`) must not alter reconstructed output:
    _ = try token_buf.appendToken(.eof, .{ .is_synthesized = true }, 28, 0, &.{}, &.{});

    try std.testing.expectEqual(@as(usize, 10), token_buf.countTokens());
    try std.testing.expectEqual(@as(usize, 1), token_buf.getTrailingTrivia(tok_fn).len);
    try std.testing.expectEqual(@as(usize, 1), token_buf.getLeadingTrivia(tok_return).len);

    var cst_arena = LosslessCstArena.init(std.testing.allocator);
    defer cst_arena.deinit();

    const root_node = try cst_arena.startNode(.source_file, tok_fn);
    const fn_node = try cst_arena.startNode(.fn_decl, tok_fn);
    _ = try cst_arena.appendLeafNode(.token_leaf, tok_fn, .{});
    _ = try cst_arena.appendLeafNode(.token_leaf, tok_main, .{});
    _ = try cst_arena.appendLeafNode(.token_leaf, tok_lparen, .{});
    _ = try cst_arena.appendLeafNode(.token_leaf, tok_rparen, .{});
    const block_node = try cst_arena.startNode(.block, tok_lbrace);
    _ = try cst_arena.appendLeafNode(.token_leaf, tok_lbrace, .{});
    _ = try cst_arena.appendLeafNode(.return_stmt, tok_return, .{});
    _ = try cst_arena.appendLeafNode(.literal_expr, tok_zero, .{});
    _ = try cst_arena.appendLeafNode(.token_leaf, tok_semi, .{});
    _ = try cst_arena.appendLeafNode(.token_leaf, tok_rbrace, .{});
    cst_arena.finishNode(block_node, .{ .child_arity_small = 5 });
    cst_arena.finishNode(fn_node, .{ .child_arity_small = 5 });
    cst_arena.finishNode(root_node, .{ .child_arity_small = 1 });

    // Verify O(1) pre-order subtree_size skipping invariant:
    const fn_rec = cst_arena.getNode(fn_node);
    try std.testing.expectEqual(@as(u32, 12), cst_arena.getNode(root_node).subtree_size);
    try std.testing.expectEqual(@as(u32, 11), fn_rec.subtree_size);
    try std.testing.expectEqual(@as(u32, 6), cst_arena.getNode(block_node).subtree_size);
    try std.testing.expectEqual(cst_arena.countNodes(), @as(usize, fn_node.asInt() + fn_rec.subtree_size));

    const reconstructed = try cst_arena.reconstructSource(std.testing.allocator, source_code, &token_buf);
    defer std.testing.allocator.free(reconstructed);
    try std.testing.expectEqualStrings(source_code, reconstructed);
}

test "test_cst_parse_depth_cap_and_ast_arena_extra_data" {
    var cst_arena = LosslessCstArena.init(std.testing.allocator);
    defer cst_arena.deinit();

    var depth_idx: usize = 0;
    while (depth_idx < MAX_PARSE_DEPTH) : (depth_idx += 1) {
        try cst_arena.pushParseState(.{ .kind = .expr_pratt_loop, .subtree_start = @intCast(depth_idx) });
    }
    try std.testing.expectError(
        error.ParseDepthExceeded,
        cst_arena.pushParseState(.{ .kind = .expr_pratt_loop }),
    );
    try std.testing.expect(cst_arena.popParseState() != null);

    var ast_arena = AstArena.init(std.testing.allocator);
    defer ast_arena.deinit();

    const root_ast = try ast_arena.appendNodeWithCst(.{
        .tag = .root,
        .main_token = TokenIndex.fromInt(0),
        .lhs = .NONE,
        .rhs = .NONE,
    }, CstNodeIndex.fromInt(0));

    const child_indices = [_]u32{ 1, 2, 3 };
    const extra_start = try ast_arena.appendExtraSlice(&child_indices);
    const hole_node = try ast_arena.appendNodeWithCst(.{
        .tag = .expr_hole,
        .main_token = TokenIndex.fromInt(0),
        .lhs = PackedOperand.initExtra(extra_start),
        .rhs = PackedOperand.initToken(TokenIndex.fromInt(4)),
    }, CstNodeIndex.fromInt(2));

    const root_items = [_]u32{hole_node.asInt()};
    ast_arena.nodes.items(.lhs)[root_ast.asInt()] = PackedOperand.initExtra(
        try ast_arena.appendExtraSlice(&root_items),
    );
    ast_arena.nodes.items(.rhs)[root_ast.asInt()] = .{ .tag = .extra, .payload = 1 };

    try std.testing.expectEqual(@as(usize, 2), ast_arena.countNodes());
    try std.testing.expectEqual(AstTag.expr_hole, ast_arena.getNode(hole_node).tag);
    try std.testing.expectEqual(CstNodeIndex.fromInt(2), ast_arena.getCstOrigin(hole_node));
    try std.testing.expectEqualSlices(u32, &child_indices, ast_arena.getExtraSlice(extra_start, 3));

    const extra_ends = try computeAstNodeExtraEnds(std.testing.allocator, &ast_arena);
    defer std.testing.allocator.free(extra_ends);
    try std.testing.expectEqual(@as(u32, 3), extra_ends[hole_node.asInt()]);
    try std.testing.expectEqual(@as(u32, 4), extra_ends[root_ast.asInt()]);

    const cst_map = try computeCstToAstMap(std.testing.allocator, 5, &ast_arena);
    defer std.testing.allocator.free(cst_map);
    try std.testing.expectEqual(root_ast, cst_map[0]);
    try std.testing.expectEqual(NodeIndex.none, cst_map[1]);
    try std.testing.expectEqual(hole_node, cst_map[2]);
}

test "test_append_token_coalesces_overflow_trivia_into_slot_14" {
    const source_code = " \t \t \t \t \t \t \t \t \t \treturn";
    var token_buf = TokenBuffer.init(std.testing.allocator);
    defer token_buf.deinit();

    var leading_pieces: [20]TriviaPiece = undefined;
    for (&leading_pieces, 0..) |*piece, i| {
        piece.* = .{
            .kind = if (i % 2 == 0) .spaces else .tabs,
            .byte_offset = @intCast(i),
            .byte_len = 1,
        };
    }

    const tok_ret = try token_buf.appendToken(.kw_return, .{}, 20, 6, &leading_pieces, &.{});
    const stored_leading = token_buf.getLeadingTrivia(tok_ret);
    try std.testing.expectEqual(@as(usize, 15), stored_leading.len);
    try std.testing.expectEqual(@as(u32, 14), stored_leading[14].byte_offset);
    try std.testing.expectEqual(@as(u16, 6), stored_leading[14].byte_len);

    var cst_arena = LosslessCstArena.init(std.testing.allocator);
    defer cst_arena.deinit();
    const reconstructed = try cst_arena.reconstructSource(std.testing.allocator, source_code, &token_buf);
    defer std.testing.allocator.free(reconstructed);
    try std.testing.expectEqualStrings(source_code, reconstructed);

    // Also verify > 15 pieces where pieces[14..] exceed 65,535 bytes ripple into earlier slots:
    const large_len: usize = 14 + 40_000 + 40_000;
    const large_buf = try std.testing.allocator.alloc(u8, large_len);
    defer std.testing.allocator.free(large_buf);
    @memset(large_buf, ' ');

    var large_token_buf = TokenBuffer.init(std.testing.allocator);
    defer large_token_buf.deinit();

    var large_pieces: [16]TriviaPiece = undefined;
    var cur_offset: u32 = 0;
    for (0..14) |slot_idx| {
        large_pieces[slot_idx] = .{
            .kind = .spaces,
            .byte_offset = cur_offset,
            .byte_len = 1,
        };
        cur_offset += 1;
    }
    large_pieces[14] = .{ .kind = .spaces, .byte_offset = cur_offset, .byte_len = 40_000 };
    cur_offset += 40_000;
    large_pieces[15] = .{ .kind = .spaces, .byte_offset = cur_offset, .byte_len = 40_000 };

    _ = try large_token_buf.appendToken(.eof, .{}, @intCast(large_len), 0, &large_pieces, &.{});
    const reconstructed_large = try cst_arena.reconstructSource(
        std.testing.allocator,
        large_buf,
        &large_token_buf,
    );
    defer std.testing.allocator.free(reconstructed_large);
    try std.testing.expectEqualSlices(u8, large_buf, reconstructed_large);
}

test "test_dr21_dr22_token_kind_helpers_and_symbol_text_exhaustiveness" {
    try std.testing.expect(TokenKind.kw_pub.isKeyword());
    try std.testing.expect(TokenKind.kw_use.isKeyword());
    try std.testing.expect(TokenKind.kw_as.isKeyword());
    try std.testing.expect(TokenKind.kw_where.isKeyword());
    try std.testing.expect(TokenKind.kw_subscript.isKeyword());
    try std.testing.expect(TokenKind.kw_yield.isKeyword());
    try std.testing.expect(TokenKind.kw_self_type.isKeyword());
    try std.testing.expect(!TokenKind.prim_type.isKeyword());
    try std.testing.expect(TokenKind.ident.isIdentifier());
    try std.testing.expect(TokenKind.type_ident.isIdentifier());
    try std.testing.expect(TokenKind.const_ident.isIdentifier());
    try std.testing.expect(!TokenKind.kw_orelse.isIdentifier());
    try std.testing.expectEqualStrings("subscript", TokenKind.kw_subscript.asSymbolText().?);
    try std.testing.expectEqualStrings("yield", TokenKind.kw_yield.asSymbolText().?);
    try std.testing.expectEqualStrings("...", TokenKind.dotdotdot.asSymbolText().?);
    try std.testing.expectEqualStrings("=>", TokenKind.fat_arrow.asSymbolText().?);
    try std.testing.expectEqualStrings(":=", TokenKind.colon_eq.asSymbolText().?);
    try std.testing.expectEqualStrings("$", TokenKind.dollar.asSymbolText().?);
    try std.testing.expectEqualStrings("+%=", TokenKind.plus_percent_eq.asSymbolText().?);
    try std.testing.expectEqualStrings("-%=", TokenKind.minus_percent_eq.asSymbolText().?);
    try std.testing.expectEqualStrings("*%=", TokenKind.star_percent_eq.asSymbolText().?);
    try std.testing.expectEqualStrings("+|=", TokenKind.plus_pipe_eq.asSymbolText().?);
    try std.testing.expectEqualStrings("-|=", TokenKind.minus_pipe_eq.asSymbolText().?);
    try std.testing.expectEqualStrings("*|=", TokenKind.star_pipe_eq.asSymbolText().?);
    try std.testing.expect(TokenKind.byte_lit.asSymbolText() == null);
    try std.testing.expect(TokenKind.byte_string_lit.asSymbolText() == null);
    try std.testing.expect(TokenKind.fmt_string_lit.asSymbolText() == null);

    var raw_idx: u8 = 0;
    while (raw_idx < 123) : (raw_idx += 1) {
        const tok_kind: TokenKind = @fromBackingInt(@intCast(raw_idx));
        const maybe_text = tok_kind.asSymbolText();
        if (raw_idx <= 48 or (raw_idx >= 60 and raw_idx <= 120)) {
            try std.testing.expect(maybe_text != null and maybe_text.?.len >= 1);
        } else {
            try std.testing.expect(maybe_text == null);
        }
    }
}

test "test_impl_decl_view_single_and_multi_target_encodings" {
    var ast_arena = AstArena.init(std.testing.allocator);
    defer ast_arena.deinit();

    const ty_u16 = try ast_arena.appendNode(.{ .tag = .prim_type, .main_token = TokenIndex.fromInt(1) });
    const ty_u32 = try ast_arena.appendNode(.{ .tag = .prim_type, .main_token = TokenIndex.fromInt(2) });
    const trait_hash = try ast_arena.appendNode(.{ .tag = .named_type, .main_token = TokenIndex.fromInt(3) });
    const fn_mem = try ast_arena.appendNode(.{ .tag = .fn_decl, .main_token = TokenIndex.fromInt(4) });

    // [1] Single-target inherent `impl u16 { fn_mem }`:
    const single_members = try ast_arena.appendExtraSlice(&.{fn_mem.asInt()});
    const inherent_impl = try ast_arena.appendNode(.{
        .tag = .impl_decl,
        .main_token = TokenIndex.fromInt(0),
        .lhs = PackedOperand.initNode(ty_u16),
        .rhs = PackedOperand.initExtra(single_members),
    });

    // [2] Multi-target trait `impl Hash for u16 | u32 { fn_mem }`:
    const multi_payload = [_]u32{
        trait_hash.asInt(),
        2,
        ty_u16.asInt(),
        ty_u32.asInt(),
        fn_mem.asInt(),
    };
    const multi_extra = try ast_arena.appendExtraSlice(&multi_payload);
    const multi_impl = try ast_arena.appendNode(.{
        .tag = .impl_decl,
        .main_token = TokenIndex.fromInt(5),
        .lhs = PackedOperand.initExtra(multi_extra),
        .rhs = .{ .tag = .extra, .payload = multi_payload.len },
    });

    const extra_ends = try computeAstNodeExtraEnds(std.testing.allocator, &ast_arena);
    defer std.testing.allocator.free(extra_ends);

    const view1 = ast_arena.getImplDeclView(inherent_impl, extra_ends);
    try std.testing.expect(view1.trait_node.isNone());
    try std.testing.expectEqual(@as(usize, 1), view1.countTargets());
    try std.testing.expectEqual(ty_u16, view1.getTarget(0));
    try std.testing.expectEqualSlices(u32, &.{fn_mem.asInt()}, view1.members);

    const view2 = ast_arena.getImplDeclView(multi_impl, extra_ends);
    try std.testing.expectEqual(trait_hash, view2.trait_node);
    try std.testing.expectEqual(@as(usize, 2), view2.countTargets());
    try std.testing.expectEqual(ty_u16, view2.getTarget(0));
    try std.testing.expectEqual(ty_u32, view2.getTarget(1));
    try std.testing.expectEqualSlices(u32, &.{fn_mem.asInt()}, view2.members);
}

test "test_extern_block_and_extern_static_ast_extra_payload_helpers" {
    var ast_arena = AstArena.init(std.testing.allocator);
    defer ast_arena.deinit();

    const ty_node = try ast_arena.appendNode(.{
        .tag = .prim_type,
        .main_token = TokenIndex.fromInt(5),
    });
    const static_words = [_]u32{
        TokenIndex.fromInt(3).asInt(),
        TokenIndex.fromInt(1).asInt(),
        @bitCast(ExternStaticFlags{
            .visibility = .public,
            .is_mut = true,
            .has_extern = true,
            .is_unsafe = false,
        }),
        2,
        1,
    };
    const static_extra = try ast_arena.appendExtraSlice(&static_words);
    const static_node = try ast_arena.appendNode(.{
        .tag = .extern_static_decl,
        .main_token = TokenIndex.fromInt(4),
        .lhs = PackedOperand.initNode(ty_node),
        .rhs = PackedOperand.initExtra(static_extra),
    });

    const block_words = [_]u32{
        TokenIndex.fromInt(1).asInt(),
        @bitCast(ExternBlockFlags{ .visibility = .pub_pkg, .is_unsafe = false }),
        0,
        2,
        static_node.asInt(),
    };
    const block_extra = try ast_arena.appendExtraSlice(&block_words);
    const block_node = try ast_arena.appendNode(.{
        .tag = .extern_block_decl,
        .main_token = TokenIndex.fromInt(0),
        .lhs = PackedOperand.initExtra(block_extra),
        .rhs = .{ .tag = .extra, .payload = block_words.len },
    });

    const decoded_static = ast_arena.getExternStaticExtra(static_node);
    try std.testing.expectEqual(TokenIndex.fromInt(3), decoded_static.static_tok);
    try std.testing.expectEqual(TokenIndex.fromInt(1), decoded_static.abi_tok);
    try std.testing.expectEqual(ExternVisibility.public, decoded_static.flags.visibility);
    try std.testing.expect(decoded_static.flags.is_mut);
    try std.testing.expect(decoded_static.flags.has_extern);
    try std.testing.expectEqual(@as(u32, 2), decoded_static.attr_start);
    try std.testing.expectEqual(@as(u32, 1), decoded_static.attr_len);

    const decoded_header = ast_arena.getExternBlockHeader(block_node);
    try std.testing.expectEqual(TokenIndex.fromInt(1), decoded_header.abi_tok);
    try std.testing.expectEqual(ExternVisibility.pub_pkg, decoded_header.flags.visibility);
    try std.testing.expectEqual(@as(u32, 0), decoded_header.attr_start);
    try std.testing.expectEqual(@as(u32, 2), decoded_header.attr_len);
    try std.testing.expectEqualSlices(u32, &.{static_node.asInt()}, ast_arena.getExternBlockItems(block_node));

    const extra_ends = try computeAstNodeExtraEnds(std.testing.allocator, &ast_arena);
    defer std.testing.allocator.free(extra_ends);
    try std.testing.expectEqual(@as(u32, 5), extra_ends[static_node.asInt()]);
    try std.testing.expectEqual(@as(u32, 10), extra_ends[block_node.asInt()]);
}

test "test_phase11_4b_cast_mode_tuple_struct_and_bit_field_ast_helpers" {
    var token_buf = TokenBuffer.init(std.testing.allocator);
    defer token_buf.deinit();

    const tok_x = try token_buf.appendToken(.ident, .{}, 0, 1, &.{}, &.{});
    const tok_as = try token_buf.appendToken(.kw_as, .{}, 2, 2, &.{}, &.{});
    const tok_pct = try token_buf.appendToken(.percent, .{}, 4, 1, &.{}, &.{});
    const tok_u8 = try token_buf.appendToken(.prim_type, .{}, 6, 2, &.{}, &.{});
    const tok_struct = try token_buf.appendToken(.kw_struct, .{}, 10, 6, &.{}, &.{});
    const tok_lparen = try token_buf.appendToken(.lparen, .{}, 20, 1, &.{}, &.{});
    const tok_bf = try token_buf.appendToken(.kw_bit_field, .{}, 30, 9, &.{}, &.{});
    const tok_pad = try token_buf.appendToken(.underscore, .{}, 45, 1, &.{}, &.{});
    const tok_field = try token_buf.appendToken(.ident, .{}, 55, 4, &.{}, &.{});

    var ast_arena = AstArena.init(std.testing.allocator);
    defer ast_arena.deinit();

    const expr_x = try ast_arena.appendNode(.{ .tag = .ident_expr, .main_token = tok_x });
    const ty_u8 = try ast_arena.appendNode(.{ .tag = .prim_type, .main_token = tok_u8 });
    const cast_lossless = try ast_arena.appendNode(.{
        .tag = .cast_expr,
        .main_token = tok_as,
        .lhs = PackedOperand.initNode(expr_x),
        .rhs = PackedOperand.initNode(ty_u8),
    });
    const cast_trunc = try ast_arena.appendNode(.{
        .tag = .cast_expr,
        .main_token = tok_pct,
        .lhs = PackedOperand.initNode(expr_x),
        .rhs = PackedOperand.initNode(ty_u8),
    });

    try std.testing.expectEqual(CastMode.lossless, ast_arena.getCastMode(&token_buf, cast_lossless));
    try std.testing.expectEqualStrings("as", ast_arena.getCastMode(&token_buf, cast_lossless).asOpText());
    try std.testing.expectEqual(tok_as, ast_arena.getCastAsToken(&token_buf, cast_lossless));
    try std.testing.expectEqual(CastMode.trunc_wrap, ast_arena.getCastMode(&token_buf, cast_trunc));
    try std.testing.expectEqualStrings("as%", ast_arena.getCastMode(&token_buf, cast_trunc).asOpText());
    try std.testing.expectEqual(tok_as, ast_arena.getCastAsToken(&token_buf, cast_trunc));

    const tuple_extra = try ast_arena.appendExtraSlice(&.{ 1, ty_u8.asInt() });
    const tuple_struct = try ast_arena.appendNode(.{
        .tag = .struct_decl,
        .main_token = tok_struct,
        .lhs = PackedOperand.initExtra(tuple_extra),
        .rhs = PackedOperand.initToken(tok_lparen),
    });
    try std.testing.expect(ast_arena.isTupleStructDecl(tuple_struct));
    try std.testing.expectEqualSlices(u32, &.{ty_u8.asInt()}, ast_arena.getStructFieldTypeNodes(tuple_struct));

    const bf_extra = try ast_arena.appendExtraSlice(&.{
        2,
        tok_pad.asInt(),
        expr_x.asInt(),
        NodeIndex.none.asInt(),
        tok_field.asInt(),
        ty_u8.asInt(),
        NodeIndex.none.asInt(),
    });
    const bf_decl = try ast_arena.appendNode(.{
        .tag = .struct_decl,
        .main_token = tok_bf,
        .lhs = PackedOperand.initNode(ty_u8),
        .rhs = PackedOperand.initExtra(bf_extra),
    });
    try std.testing.expectEqual(@as(usize, 2), ast_arena.getBitFieldMemberCount(bf_decl));
    const mem0 = ast_arena.getBitFieldMember(bf_decl, 0);
    try std.testing.expect(mem0.isPadding(&token_buf));
    try std.testing.expectEqual(expr_x, mem0.type_or_width_node);
    const mem1 = ast_arena.getBitFieldMember(bf_decl, 1);
    try std.testing.expect(!mem1.isPadding(&token_buf));
    try std.testing.expectEqual(ty_u8, mem1.type_or_width_node);

    const extra_ends = try computeAstNodeExtraEnds(std.testing.allocator, &ast_arena);
    defer std.testing.allocator.free(extra_ends);
    try std.testing.expectEqual(@as(u32, 2), extra_ends[tuple_struct.asInt()]);
    try std.testing.expectEqual(@as(u32, 9), extra_ends[bf_decl.asInt()]);
}
