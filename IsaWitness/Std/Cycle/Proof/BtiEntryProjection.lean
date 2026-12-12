module
public import IsaWitness.Std.Cycle.Proof.S3RetryEodV2
public import IsaWitness.Std.Cycle.Proof.S3SvcCallsV
public import IsaWitness.Std.Cycle.Proof.UndefinedProjection
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesb
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Release
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false


set_option maxHeartbeats 600000 in
public theorem trapReceipt_projection {s t : State} {el : BitVec 2} {rec : ExceptionRecord}
    (ready : CycleExecReady s) (lvl : el = 1#2 ∨ el = 2#2 ∨ el = 3#2)
    (receipt : Iesb.Receipt Iesb.entrySub el rec s.regs._PC 0 s t)
    (low : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) :
    t.regs.PSTATE.EL = el ∧ t.regs.bank_BitVec_64 (elrOf el) = s.regs._PC ∧ projRegs t = projRegs s := by
  obtain ⟨_, _, _, saved, _, ps, _, _, fp, _⟩ := id receipt
  have ht : t.regs.PSTATE.EL = el := by
    simp only [ps, entryPState, apply_ite ProcState.EL, ite_self]
  have kept := entryKept_of_receipt (extra := []) (s := s.regs) (t := t.regs)
    lvl rfl (by simpa only [List.append_nil] using fp)
  have user := ((cycleExecReady_iff _).1 ready).1.user
  have eq := projRegs_of_receipt (sub := Iesb.entrySub) (rec := rec) (ret := s.regs._PC) (off := 0)
    (s := s) (M := fun a b => b.mem = a.mem ∧ b.tags = a.tags)
    user.el0 user.aarch64 lvl ht receipt kept low
  exact ⟨ht, saved, by simpa only [← projRegs_pc_el0 user.el0] using eq⟩

public theorem btiEntry_projection {x s : State} (h : ExecW x s) (va : BitVec 52) :
    ∃ t, AArch64_BranchTargetException va s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ ExceptionOutcome .otherSync s t ∧
      t.regs.bank_BitVec_64 (elrOf t.regs.PSTATE.EL) = s.regs._PC ∧ projRegs t = projRegs s ∧
      ∀ u, SyncEnd t u → projRegs u = projRegs s := by
  have enc : s.regs.__ThisInstrEnc ≠ .__T16 := by
    rw [thisInstrA64_iff.1 (execW_iff.1 h).2.1.2]
    intro e; cases e
  obtain ⟨t, el, _, tr, ep, level, _, _, receipt, outcome, _, low⟩ :=
    branchTargetException_call_from_sV va s h.1 h.2.1.1 enc
  obtain ⟨ht, saved, eq⟩ := trapReceipt_projection h.1 (level.imp_right Or.inl) receipt low
  have nz : t.regs.PSTATE.EL ≠ 0#2 := by rw [ht]; rcases level with rfl | rfl <;> decide
  exact ⟨t, tr, ep, outcome, by rw [ht, saved], eq, fun u sync => (projRegs_of_syncEnd sync ep nz).trans eq⟩

end IsaWitness.Std.Cycle.Proof
