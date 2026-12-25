import Lean
import RubyCore.Booted

open RubyCore

namespace OsemEventMethods

def extractedAbstractWordCount : RubyCore.Expr :=
  RubyCore.Expr.def'
    "abstract_word_count"
    [RubyCore.Param.req "abstract_text"]
    (RubyCore.Expr.send
      (some (RubyCore.Expr.send
         (some (RubyCore.Expr.send
            (some (RubyCore.Expr.var (RubyCore.VarKind.lvar) "abstract_text"))
            "to_s"
            []
            none))
         "split"
         []
         none))
      "size"
      []
      none)

def expectedAbstractWordCount : RubyCore.Expr :=
  .def' "abstract_word_count" [.req "abstract_text"]
    (.send (some (.send (some (.send (some (.var .lvar "abstract_text")) "to_s" [] none))
      "split" [] none)) "size" [] none)

theorem extracted_abstract_word_count_matches_projection :
    extractedAbstractWordCount = expectedAbstractWordCount := rfl

#print axioms extracted_abstract_word_count_matches_projection

end OsemEventMethods
