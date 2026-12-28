import ML50IR.Memory
import ML50IR.Functional
import ML50IR.Hardware
import ML50IR.Refinement
import ML50IR.External

/-!
# ML50 IR aggregate

The per-issue modules are imported here so `lake build ML50IR` checks every
definition and proof in one pass.  The modules deliberately do not import the
Ruby/Rails formalisation: the ML50 IR layers are independent and fail closed on
constructs they do not model.
-/
