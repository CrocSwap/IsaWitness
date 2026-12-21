/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.ModelIface.Step.Cycle.CycleEpilogueDefs
public import IsaWitness.ModelIface.Arch.Interface.S3TakeExcSveSme
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.S3CallSub.Exc
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleEpilogue

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Mem
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Exception
open IsaWitness.Std.UserView IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Step.S3Undef

namespace IsaWitness.ModelIface.Step.SveV1
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

variable [IsaWitness.ModelIface.Step.StepFacts]

def Taken (m : SailM Unit) (s : State) : Prop :=
  ∃ t, m s = .error (.User (.Error_ExceptionTaken ())) t ∧ StepInt.CycleEpilogueReady t

theorem btiTaken (va : BitVec 52) (s : State) (phase : CycleExecReady s)
    (live : EntryLivenessConfig s.regs) (off : featureAt s.regs .FEAT_TME = false)
    (enc : s.regs.«__ThisInstrEnc» = .__A64) :
    Taken (AArch64_BranchTargetException va) s := by
  obtain ⟨next, entry, ⟨rec, hty, _, hpa, hNext⟩, same, hLead⟩ :=
    branchTargetException_handoff_with_record va s phase.1.user.el0
      phase.1.user.noAArch32Above.2.2
  let target := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
  have levels : target = EL1 ∨ target = EL2 := by
    unfold target; rw [undefTarget_eq]; split <;> simp
  have hEl2 : target = EL2 → (el2Enabled s).1 = true := undefTarget_el2 _ _
  obtain ⟨_, _, t, _, _, _, _, run, _, _, ready⟩ :=
    routed_take_pf s phase live off enc target (levels.imp_right Or.inl) hEl2
      (m := AArch64_BranchTargetException va) (kind := .Exception_BranchTarget)
      (by simp [EntryReportKind]) ⟨next, entry, ⟨rec, hty, hpa, hNext⟩, same, hLead⟩
  refine ⟨t, run, ?_⟩
  rw [cycleEpilogueReady_iff, cycleEndRouting_iff]
  exact ready

variable [IsaWitness.ModelIface.Arch.S3TakeExcSveSme.Facts]

theorem fpTaken (target : BitVec 2) (s : State) (phase : CycleExecReady s)
    (live : EntryLivenessConfig s.regs) (off : featureAt s.regs .FEAT_TME = false)
    (enc : s.regs.«__ThisInstrEnc» = .__A64)
    (route : target = EL1 ∨ (target = EL2 ∧ el2At s.regs = true) ∨ target = EL3) :
    Taken (AArch64_AdvSIMDFPAccessTrap target) s := by
  have user := phase.1.user
  obtain ⟨next, mid, ⟨rec, el, casesEl, pa, eq⟩, same, lead⟩ :=
    S3CallSub.fpTrap_handoff target s user.noAArch32Above user.aa64el0 user.aarch64
  have levels : el = EL1 ∨ (el = EL2 ∧ el2At s.regs = true) ∨ el = EL3 := by
    rcases casesEl with ⟨rfl, h, _⟩ | ⟨rfl, _⟩
    · exact .inr (.inl ⟨rfl, h⟩)
    · exact route
  have he : el = EL2 → (el2Enabled s).1 = true := by
    rw [SimdAccess.el2EnabledSites s user.noAArch32Above user.aa64el0]
    rcases levels with rfl | ⟨rfl, h⟩ | rfl
    · intro h; cases h
    · exact fun _ => h
    · intro h; cases h
  have kind : EntryReportKind rec.exceptype := by
    rcases casesEl with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [h, EntryReportKind]
  obtain ⟨_, _, t, _, _, _, _, run, _, _, ready⟩ :=
    routed_take_pf s phase live off enc el (levels.imp_right (Or.imp_left And.left)) he
      (m := AArch64_AdvSIMDFPAccessTrap target) kind
      ⟨next, mid, ⟨rec, rfl, pa, eq⟩, same, lead⟩
  refine ⟨t, run, ?_⟩
  rw [cycleEpilogueReady_iff, cycleEndRouting_iff]
  exact ready

end IsaWitness.ModelIface.Step.SveV1
