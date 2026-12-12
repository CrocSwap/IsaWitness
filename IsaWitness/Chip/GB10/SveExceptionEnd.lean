/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTakenEnd
public import IsaWitness.Std.Arch.Exception.Internal.EntryIesbObserved
import all IsaWitness.Std.Cycle.Proof.EntrySyncEnd
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesb

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxRecDepth 15000

/-- A taken exception leaves the vector PC, target level and saved return
address intact through the actual cycle epilogue. -/
theorem sve_exception_end {before z final : State} {el : BitVec 2} {rec : ExceptionRecord}
    {ret : BitVec 64} {off : Int} (ctx : Iesb.EntryCtx el before) (quiet : CatchQuiet before)
    (taken : AArch64_TakeException el rec ret off before = .error (.User (.Error_ExceptionTaken ())) z)
    (phase : CycleEpilogueReady z) (done : userEnd z = .ok () final) :
    final.regs._PC = z.regs._PC ∧ final.regs.PSTATE.EL = z.regs.PSTATE.EL ∧
    final.regs.PSTATE.EL = el ∧ final.regs.bank_BitVec_64 (elrOf el) = ret ∧
    Iesb.Receipt Iesb.entrySub el rec ret off before z := by
  have branch := (entry_cut_facts el ctx.el_ne0 rec ret off before z ctx quiet taken).1
  obtain ⟨pc,level,e1,e2,e3⟩ := sve_taken_end phase branch done
  have receipt := ((Iesb.takeException_observed el rec ret off before ctx quiet).2 _ _ taken).2
  refine ⟨pc,level,?_,?_,receipt⟩
  · obtain ⟨_,_,_,_,_,ps,_⟩ := receipt
    simp only [level,ps,entryPState,apply_ite ProcState.EL,ite_self]
  · obtain ⟨_,_,_,saved,_⟩ := receipt
    refine Eq.trans ?_ saved
    unfold elrOf
    split <;> assumption

end IsaWitness.Chip.GB10
end
