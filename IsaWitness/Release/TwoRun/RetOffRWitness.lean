/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.RetOffR
public import IsaWitness.Release.Export.LtbCt0Witness
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.TwoRunFacts

/-!
# `Release.TwoRun.RetOffRWitness`: the RET R-rules' start hypotheses are satisfiable

Non-vacuity for `ret_decodeExecute_spair_offR` / `_offSR` (reviewer-2's standing rule): the CT0
witness entry states `LtbCt0Witness.stK k` (irqwitness) are RET-ready (`UserReady RET.form`), have
the clean SEE latch (`SEE = -1`, the card's `R`), and meet `ProfOffInv`. So the start label's
`I ∧ R` with `hready` and `hI` is met by concrete states.
-/

public section
namespace IsaWitness.Release.TwoRun
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Forms IsaWitness.Forms.Impl
open IsaWitness.Release.Export.LtbCt0Witness
set_option autoImplicit false

/-- The CT0 witness entry states are RET-ready, with SEE clean and profiling off. -/
theorem retR_nonvacuous (k : Bool) :
    UserReady Impl.Forms.Branch.RET.form (stK k) ∧ Register.SEE.get (stK k).regs = -1 ∧
      ProfOffInv (stK k).regs := by
  have hsee : Register.SEE.get regsK = -1 := by decide +kernel
  have hb : IsaWitness.ModelIface.Arch.BranchProfOff.BrbeOffR (stK k).regs := by
    rw [regs_stK]; unfold IsaWitness.ModelIface.Arch.BranchProfOff.BrbeOffR; decide +kernel
  have hp : IsaWitness.Forms.TwoRun.ProfInv (stK k).regs := by
    rw [regs_stK]; unfold IsaWitness.Forms.TwoRun.ProfInv; decide +kernel
  haveI := IsaWitness.Std.SveV1.stepSupplier
  have hpo : ProfOffInv (stK k).regs := profOffInv_of_off (off k) hb hp
  refine ⟨⟨el, nRW, (chip k).aa64el0, ?_, ?_, (chip k).noAArch32Above,
    (chip k).implementationParameters, (chip k).securityEncoding, census⟩, hsee, hpo⟩
  · show Register.SEE.get regsK < _
    rw [hsee]; decide
  · intro fl h; cases h

end IsaWitness.Release.TwoRun
