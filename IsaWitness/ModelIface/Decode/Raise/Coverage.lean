module
public import IsaWitness.ModelIface.Decode.Raise.Top
public import IsaWitness.Cycle.Interface.S7

/-! S7c (D776; amended D804/D806 option B and D836 SEE latch): decoder coverage. A word outside the
inventory and outside every enabled non-inventory root raises an unallocated, unpredictable or SEE
exception, or, with a branch-target fault pending, runs to the branch-target exception. -/
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle

namespace IsaWitness.ModelIface.Decode.Raise

variable [hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [hAe : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
  [hVl : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts]
  [hBs : IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [hRg : IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
include hEod hAe hVl hBs hRg

public theorem s7_decoder_coverage : s7_decoder_coverage_stmt := by
  intro w hnone real _ pc s hready hscope
  rcases decodeEnds (real := real) pc w s ⟨hnone, hscope, DecodeReady.of_cycle hready⟩ with
    h | ⟨hb, u, hu, x, t, he, hu'⟩
  · exact Or.inl h
  · exact Or.inr ⟨hb, u, hu, he.trans hu'.symm⟩

end IsaWitness.ModelIface.Decode.Raise
