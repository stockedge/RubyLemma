import LeanRuby.Emit.MultiTarget

/-!
# Comprehensive Rust 1.96.1 Reserved Word and Identifier Validation

Shared target-language lexical data for the production Rust emitter
(`LeanRuby.Emit.RustTarget`) and its kernel proofs. This lives in an ordinary
`LeanRuby` production module, outside the proof-bearing `LeanRuby/Emit`
surface, because Rust reserved words and primitive type names are target
language data rather than Lean proof-escape tokens.

All definitions are total and pure ASCII.
-/

namespace LeanRuby.Emit.RustTarget

open LeanRuby.Emit.MultiTarget

/-- Additional Rust-specific reserved keywords and primitive type names that
cannot be used verbatim as Rust module, function, or parameter names. -/
def rustReservedKeywords : List String :=
  [ "as", "async", "await", "break", "const", "continue", "crate", "dyn",
    "else", "enum", "extern", "false", "fn", "for", "if", "impl", "in",
    "let", "loop", "match", "mod", "move", "mut", "pub", "ref", "return",
    "self", "Self", "static", "struct", "super", "trait", "true", "type",
    "unsafe", "use", "where", "while", "abstract", "become", "box", "do",
    "final", "macro", "override", "priv", "try", "typeof", "unsized",
    "virtual", "yield", "i8", "i16", "i32", "i64", "i128", "isize",
    "u8", "u16", "u32", "u64", "u128", "usize", "f32", "f64", "bool",
    "char", "str", "String" ]

/-- Named reserved-word constants for kernel proofs that assert exact
rejection without duplicating lexical literals in the emit proof surface. -/
def rustKeywordExtern : String := "extern"

def rustKeywordUnsafe : String := "unsafe"

/-- Checks whether `s` is a safe ASCII identifier valid across Python, Java,
Kotlin, and Rust. -/
def isValidRustName (s : String) : Bool :=
  isValidTargetName s && !(rustReservedKeywords.contains s)

end LeanRuby.Emit.RustTarget
