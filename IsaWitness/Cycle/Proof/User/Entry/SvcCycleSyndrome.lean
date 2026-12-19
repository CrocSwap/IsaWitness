/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Entry.EntryEndRegs
public import IsaWitness.Cycle.Proof.User.Entry.OtherCycleSyndrome
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Ec
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.Cycle.Interface.Kit

public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Release
namespace IsaWitness.Cycle.Proof.User.Entry
set_option autoImplicit false

/-- An A64 SVC receipt from EL0 reports EC 0x15, including after the cycle epilogue. -/
theorem svc_cycle_syndrome [IsaWitness.ModelIface.ModelFacts.ForArch]
    [ec : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Ec.Facts]
    [feat : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Feat.Facts]
    [IsaWitness.ModelIface.Step.UserSyncEnd.Facts]
    {s u : State} (user : Debug.UserCtx s) (ha : ThisInstrA64 s.regs)
    (entry : ExceptionOutcome .svc s u) (ready : CycleEpilogueReady u) :
    ((Boundary.entryEsr u).toNat >>> 26) % 64 = 0x15 ∧
    ∀ t, SyncEnd u t → Boundary.entryEsr t = Boundary.entryEsr u ∧
      ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x15 := by
  obtain ⟨el, rec, _, _, levels, cl, ht, ⟨q, _, reads, _, _, _, _, esr, _⟩, _⟩ := entry
  have kind : rec.exceptype = .Exception_SupervisorCall := by
    generalize rec.exceptype = e at cl ⊢
    cases e <;> first | rfl | cases cl
  have lower : s.regs.PSTATE.EL.toNat < el.toNat := by
    rw [user.el0]; rcases levels with rfl | rfl <;> decide
  have mode := feat.usingAArch32_false s user.aarch64 (by simp [user.aa64el0])
  have enc : s.regs.«__ThisInstrEnc» ≠ .__T16 := by
    unfold ThisInstrA64 at ha
    rw [ha]; intro h; cases h
  have cls := ec.exceptionClassLowerV2 .Exception_SupervisorCall 21 el s rfl lower mode enc
  have rep : reports rec = true := by simp [reports, kind] <;> decide
  obtain ⟨_, _, _, _, _, _, _, _, _, _, query, _⟩ := reads
  obtain ⟨_, ok, _⟩ := query rep
  have same : entryExc el rec q.nv2 = rec := by
    have ne : (Exception.Exception_SupervisorCall == Exception.Exception_NV2DataAbort) =
        false := by decide
    simp [entryExc, kind, ne]
  rw [same, kind] at ok
  obtain ⟨_, actual, _⟩ := cls
  rw [ok] at actual
  have hq : q.ec = (21 : Int) := by
    injection actual with eq
    exact congrArg Prod.fst eq
  have bank : Boundary.entryEsr u = u.regs.bank_BitVec_64 (esrOf el) := by
    unfold Boundary.entryEsr
    rw [ht]; rcases levels with rfl | rfl <;> rfl
  have code : ((Boundary.entryEsr u).toNat >>> 26) % 64 = 0x15 := by
    rw [bank, esr rep, esrValue_class, hq]
    decide
  refine ⟨code, fun t finish => ?_⟩
  have kept := syncEnd_keeps_entryEsr finish ready (by
    rw [ht]; rcases levels with rfl | rfl <;> decide)
  exact ⟨kept, by rw [kept]; exact code⟩

end IsaWitness.Cycle.Proof.User.Entry
