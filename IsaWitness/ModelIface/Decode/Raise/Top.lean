module
public import IsaWitness.ModelIface.Decode.Raise.Groups

/-! S7c: the whole A64 decoder ends (`Ends`) on a word of the S7c scope (mirrors
`FallThrough.decodeFallThrough`; unallocated groups go straight to the terminal fallback). -/
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode.SimdRouting IsaWitness.ModelIface.Decode
set_option maxRecDepth 8192

namespace IsaWitness.ModelIface.Decode.Raise

variable [hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [hAe : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
  [hVl : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts]
  [hBs : IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [hRg : IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
include hEod hAe hVl hBs hRg

/-- **Whole-decoder outcome.** Under the S7c hypotheses the decoder raises an unallocated,
unpredictable or SEE exception, or, with a branch-target fault pending, runs to the branch-target
exception from a state latched from `s`. -/
public theorem decodeEnds {real : Type} [SailReal real] (pc : Int) (w : BitVec 32) (s : State)
    (c : Ctx w s) : Ends (__DecodeA64 (real := real) pc w : SailM Unit) s := by
  unfold __DecodeA64
  try dsimp only
  repeat' split
  all_goals first
    | exact reserved_ends (real := real) pc w s c
    | exact dataProcImm_ends (real := real) pc w s c
    | exact branchExcSys_ends (real := real) pc w s c
    | exact dataProcReg_ends (real := real) pc w s c
    | exact sve_ends (real := real) pc w s c
    | exact sme_ends (real := real) pc w s c
    | exact ldst_ends (real := real) pc w s c
    | exact simd_ends (real := real) pc w s c
    | exact fallback_ends c

end IsaWitness.ModelIface.Decode.Raise
