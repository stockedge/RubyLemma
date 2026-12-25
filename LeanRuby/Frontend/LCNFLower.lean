import LeanRuby.Frontend.Naming
import LeanRuby.Frontend.TypeLower
import LeanRuby.Frontend.PrimMap
import LeanRuby.Frontend.Collect
import LeanRuby.Frontend.AdtExtract
import LeanRuby.Frontend.Lower
import LeanRuby.Frontend.Transpile
import LeanRuby.Frontend.Acceptance

/-!
Facade module: the frontend used to live in this single file. Importing it still provides
the complete frontend API (`transpileModules`, `TranspileReport`, `lowerTyChecked`, ...), which
is now split by responsibility into `LeanRuby.Frontend.*`.
-/
namespace LeanRuby.Frontend

/-- Former home of the proof audit; the implementation is `LeanRuby.disallowedAxioms` in `LeanRuby.ProofAudit`. -/
abbrev disallowedProofAxioms := LeanRuby.disallowedAxioms

end LeanRuby.Frontend
