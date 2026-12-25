import Std.Data.HashMap
import Std.Data.HashSet
import LeanRuby.CoreToRuby.RubyAST

/-! # Ruby naming and escaping

Maps Lean names and text to Ruby identifiers, constants and literals:

* snake_case method/local/member names and CamelCase constants (`toSnakeCase`, `toConstPart`);
* the reserved-name tables that keep generated names from shadowing Ruby/Object/Module/Data
  methods or Ruby constants;
* escaping of string literals and comment text (`escapeRubyStr`, `escapeForRubyComment`).

Nothing here looks at expressions; `LeanRuby.Emit.Expr` and later files build on it. -/

namespace LeanRuby.Emit

open LeanRuby.CoreToRuby

private def containsSub (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

private def rubyKeywords : List String :=
  [ "BEGIN", "END", "alias", "and", "begin", "break", "case", "class", "def",
    "defined?", "do", "else", "elsif", "end", "ensure", "false", "for", "if",
    "in", "module", "next", "nil", "not", "or", "redo", "rescue", "retry",
    "return", "self", "super", "then", "true", "undef", "unless", "until",
    "when", "while", "yield", "__FILE__", "__LINE__", "__ENCODING__" ]

/-- Methods of BasicObject/Object/Kernel/Module (public and private instance methods) that a
generated wrapper must not shadow. The wrappers are module methods installed by `extend self`, so
they sit in front of these in the singleton's method lookup: a wrapper named `method` would break
`Probe.method(:format)`, `format`/`puts`/`raise` would be hijacked inside workers, and `private`
(emitted below the wrappers) would call the user's function instead of `Module#private`.
Only identifier-shaped names are listed because `toSnakeCase` cannot produce `?`/`!`/operator names.
Regenerate with (union over every installed Ruby, currently 3.4.5, 3.4.9, 4.0.4-4.0.6):
  (Object.instance_methods + Object.private_instance_methods + Module.instance_methods +
   Module.private_instance_methods + Kernel.instance_methods + Kernel.private_instance_methods +
   BasicObject.instance_methods + BasicObject.private_instance_methods)
  .map(&:to_s).uniq.sort.grep(/\A[a-z_][a-z0-9_]*\z/) -/
private def reservedModuleMethods : Std.HashSet String :=
  Std.HashSet.ofList [
    "__callee__", "__dir__", "__id__", "__method__", "__send__", "abort",
    "alias_method", "ancestors", "append_features", "at_exit", "attr", "attr_accessor",
    "attr_reader", "attr_writer", "autoload", "binding", "caller", "caller_locations",
    "catch", "class", "class_eval", "class_exec", "class_variable_get", "class_variable_set",
    "class_variables", "clone", "const_added", "const_get", "const_missing", "const_set",
    "const_source_location", "constants", "define_method", "define_singleton_method", "deprecate_constant", "display",
    "dup", "enum_for", "eval", "exec", "exit", "extend",
    "extend_object", "extended", "fail", "fork", "format", "freeze",
    "gem", "gem_original_require", "gets", "global_variables", "hash", "include",
    "included", "included_modules", "initialize", "initialize_clone", "initialize_copy", "initialize_dup",
    "inspect", "instance_eval", "instance_exec", "instance_method", "instance_methods", "instance_variable_get",
    "instance_variable_set", "instance_variables", "instance_variables_to_inspect", "itself", "lambda", "load",
    "local_variables", "loop", "method", "method_added", "method_missing", "method_removed",
    "method_undefined", "methods", "module_eval", "module_exec", "module_function", "name",
    "object_id", "open", "p", "pp", "prepend", "prepend_features",
    "prepended", "print", "printf", "private", "private_class_method", "private_constant",
    "private_instance_methods", "private_methods", "proc", "protected", "protected_instance_methods", "protected_methods",
    "public", "public_class_method", "public_constant", "public_instance_method", "public_instance_methods", "public_method",
    "public_methods", "public_send", "putc", "puts", "raise", "rand",
    "readline", "readlines", "refine", "refinements", "remove_class_variable", "remove_const",
    "remove_instance_variable", "remove_method", "require", "require_relative", "ruby2_keywords", "select",
    "send", "set_temporary_name", "set_trace_func", "singleton_class", "singleton_method", "singleton_method_added",
    "singleton_method_removed", "singleton_method_undefined", "singleton_methods", "sleep", "spawn", "sprintf",
    "srand", "syscall", "system", "tap", "test", "then",
    "throw", "to_enum", "to_s", "trace_var", "trap", "undef_method",
    "undefined_instance_methods", "untrace_var", "using", "warn", "yield_self"
  ]

/-- Methods a `Data` member accessor must not override: the public Object/Kernel/Data instance
methods (`hash` as a `String` field breaks `Array#uniq`, `inspect`/`to_h`/`members`/`with` break
Data itself) plus `deconstruct`/`deconstruct_keys`, which `case ... in` patterns call, and the
`initialize*`/`method_missing` hooks. Fields are read through `DATA_DECONSTRUCT` by index, so
renaming a member never changes behaviour. Generated like `reservedModuleMethods`, from
`Object/Kernel/BasicObject.instance_methods + Data.instance_methods` plus the hooks above. -/
private def reservedDataMembers : Std.HashSet String :=
  Std.HashSet.ofList [
    "__id__", "__send__", "class", "clone", "deconstruct", "deconstruct_keys",
    "define_singleton_method", "display", "dup", "enum_for", "extend", "freeze",
    "hash", "initialize", "initialize_clone", "initialize_copy", "initialize_dup", "inspect",
    "instance_eval", "instance_exec", "instance_variable_get", "instance_variable_set", "instance_variables", "itself",
    "members", "method", "method_missing", "methods", "object_id", "private_methods",
    "protected_methods", "public_method", "public_methods", "public_send", "remove_instance_variable", "send",
    "singleton_class", "singleton_method", "singleton_methods", "tap", "then", "to_enum",
    "to_h", "to_s", "with", "yield_self"
  ]

def reservedRubyConsts : Std.HashSet String :=
  [ "Data", "Object", "Module", "Class", "Kernel", "String", "Integer",
    "Array", "Hash", "Struct", "Range", "Exception", "ArgumentError", "RuntimeError",
    "LeanRuntime", "Encoding", "StandardError", "BasicObject", "Option",
    "Prod", "Numeric", "Float", "Symbol", "TrueClass", "FalseClass",
    "NilClass", "IO", "File", "Dir", "Math", "Comparable", "Enumerable" ].foldl
    (fun s c => s.insert c) {}

private def encodeCharSnake (c : Char) : String :=
  if c.toNat >= 128 then
    s!"u{String.ofList (Nat.toDigits 16 c.toNat)}"
  else
    String.singleton c

def toSnakeCase (s : String) : String :=
  let rec go (prevLower : Bool) : List Char → List Char
    | [] => []
    | c :: rest =>
      if c == '.' || c == '-' || c == ' ' then
        '_' :: go false rest
      else if c.toNat >= 128 then
        let enc := (encodeCharSnake c).toList
        enc ++ go true rest
      else if c.isUpper then
        let prefixChars := if prevLower then ['_'] else []
        prefixChars ++ [c.toLower] ++ go false rest
      else if c.isAlphanum || c == '_' then
        c :: go c.isLower rest
      else
        '_' :: go false rest
  let res := String.ofList (go false s.toList)
  let parts := (res.splitOn "_").filter (!·.isEmpty)
  let joined := String.intercalate "_" parts
  let base := if joined.isEmpty then "fn" else joined
  let safe := if base.front.isDigit then s!"m_{base}" else base
  if rubyKeywords.contains safe then s!"{safe}_val" else safe

def toConstPart (s : String) : String :=
  let sanitized := String.join (s.toList.map fun c =>
    if c.toNat >= 128 then s!"u{String.ofList (Nat.toDigits 16 c.toNat)}"
    else if c.isAlphanum || c == '_' then String.singleton c
    else "_")
  let parts := (sanitized.splitOn "_").filter (!·.isEmpty)
  let camel := String.join (parts.map fun part =>
    match part.toList with
    | [] => ""
    | c :: cs =>
      let head := if c.isAlpha then c.toUpper else c
      String.ofList (head :: cs))
  let safe := if camel.isEmpty then "Type" else camel
  -- `BEGIN` and `END` are Ruby keywords, so `module BEGIN` / `END = ...` do not parse.
  if safe == "BEGIN" || safe == "END" then s!"C{safe}"
  else if safe.front.isDigit || !safe.front.isUpper then s!"T{safe}" else safe

def shortLeanName (full : String) : String :=
  match (full.splitOn ".").reverse with
  | last :: _ => last
  | [] => full

/-- Ruby member names for one constructor's fields, unique within the `Data.define` call and never
overriding a Data/Object method. `end` and `endVal` (or `fooBar` and `foo_bar`) both snake-case to
the same name, which `Data.define` rejects as a duplicate member. -/
def memberNames (fields : List FieldInfo) : List String :=
  let (names, _) := fields.foldl (init := (#[], ({} : Std.HashSet String))) fun (names, used) f =>
    let base := toSnakeCase f.name
    let safe := if reservedDataMembers.contains base then s!"{base}_field" else base
    let final := freshName used safe
    (names.push final, used.insert final)
  names.toList

def methodRubyName (full : String) : String :=
  let raw :=
    if containsSub full "._at_." || containsSub full "__local_" ||
       containsSub full "._redArg" || containsSub full "._lam_" then
      toSnakeCase (String.intercalate "_" (full.splitOn "."))
    else
      toSnakeCase (shortLeanName full)
  if reservedModuleMethods.contains raw then s!"{raw}_fn" else raw

def indentLines (n : Nat) (s : String) : String :=
  let pad := String.ofList (List.replicate (n * 2) ' ')
  let lines := s.splitOn "\n"
  String.intercalate "\n" (lines.map fun l => if l.isEmpty then "" else pad ++ l)

/-- Characters printed as `\u{...}` instead of raw. Besides control characters these are the ones
that make source text misleading or end a Ruby line without being visible: Unicode line
separators, bidi controls (Trojan Source), zero-width marks and the BOM. -/
private def needsUnicodeEscape (c : Char) : Bool :=
  let n := c.toNat
  n < 32 || (127 ≤ n && n ≤ 0x9F) || n == 0x061C || (0x200B ≤ n && n ≤ 0x200F) ||
  n == 0x2028 || n == 0x2029 || (0x202A ≤ n && n ≤ 0x202E) || (0x2060 ≤ n && n ≤ 0x2069) ||
  n == 0xFEFF

private def unicodeEscape (c : Char) : String :=
  s!"\\u\{{String.ofList (Nat.toDigits 16 c.toNat)}}"

/-- Makes arbitrary Lean text safe to embed in a one-line Ruby `#` comment. -/
def escapeForRubyComment (s : String) : String :=
  String.join (s.toList.map fun c => if needsUnicodeEscape c then unicodeEscape c else String.singleton c)

def escapeRubyStr (s : String) : String :=
  let rec go : List Char → String
    | [] => ""
    | '\\' :: cs => "\\\\" ++ go cs
    | '"' :: cs => "\\\"" ++ go cs
    | '#' :: cs => "\\#" ++ go cs
    | '\n' :: cs => "\\n" ++ go cs
    | '\r' :: cs => "\\r" ++ go cs
    | '\t' :: cs => "\\t" ++ go cs
    | c :: cs =>
      if needsUnicodeEscape c then
        unicodeEscape c ++ go cs
      else
        String.singleton c ++ go cs
  "\"" ++ go s.toList ++ "\""

def sanitizeLocal (raw : String) : String :=
  let s := toSnakeCase raw
  -- A leading `_` is reserved for generated names (`_impl_*`, `_step_*`, `_guard_*`, the `_` placeholder binder).
  if rubyKeywords.contains s || s.startsWith "_" then
    s!"v_{s}"
  else s

end LeanRuby.Emit
