import ML50.Syntax

namespace ML50

def rubyProfile : SemanticProfile :=
  { id := "ruby_4", divMode := .floorDiv, intWidth := .unbounded,
    overflowMode := .arbitrary, truthiness := .rubyish, boolAsInt := false }

def pythonProfile : SemanticProfile :=
  { id := "python_3_12", divMode := .floorDiv, intWidth := .unbounded,
    overflowMode := .arbitrary, truthiness := .pythonic, boolAsInt := true }

def goProfile : SemanticProfile :=
  { id := "go_1_22", divMode := .truncDiv, intWidth := .signed64,
    overflowMode := .wrap, truthiness := .strictBool, boolAsInt := false }

def perlIntegerProfile : SemanticProfile :=
  { goProfile with id := "perl_5_42_integer" }

def tsProfile : SemanticProfile :=
  { id := "typescript_5", divMode := .binary64, intWidth := .ieee754Safe,
    overflowMode := .exactBinary64, truthiness := .ecmascript, boolAsInt := false }

def jsProfile : SemanticProfile := { tsProfile with id := "javascript_es2024" }

def cProfile : SemanticProfile :=
  { id := "c_17", divMode := .truncDiv, intWidth := .signed32,
    overflowMode := .ubError, truthiness := .strictBool, boolAsInt := true }

def cppProfile : SemanticProfile := { cProfile with id := "cpp_20" }

def rustProfile : SemanticProfile :=
  { goProfile with id := "rust_1", overflowMode := .panic }

def javaProfile : SemanticProfile :=
  { goProfile with id := "java_21", intWidth := .signed32 }

def csharpProfile : SemanticProfile := { javaProfile with id := "csharp_12" }

def kotlinProfile : SemanticProfile := { javaProfile with id := "kotlin_2_2_21" }

def scalaProfile : SemanticProfile := { javaProfile with id := "scala_3_3_6" }

def vbIntegerProfile : SemanticProfile :=
  { javaProfile with id := "dotnet_vb_16_9", overflowMode := .panic }

def sqliteProfile : SemanticProfile :=
  { goProfile with id := "sqlite_3", divMode := .sqlite, overflowMode := .promoteReal }

def fortranProfile : SemanticProfile :=
  { cProfile with id := "fortran_2018", boolAsInt := false }

def luaProfile : SemanticProfile :=
  { id := "lua_5_4_8", divMode := .floorDiv, intWidth := .signed64,
    overflowMode := .wrap, truthiness := .rubyish, boolAsInt := false }

def vbscriptProfile : SemanticProfile :=
  { javaProfile with id := "vbscript_wsh", overflowMode := .panic }

def assemblyProfile : SemanticProfile :=
  { goProfile with id := "assembly_x86_64" }

end ML50
