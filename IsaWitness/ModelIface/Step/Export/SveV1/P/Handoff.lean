/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.S3TakeExcSveSme
public import IsaWitness.Cycle.Interface.S3.Calls
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Decode.Outcome.OutcomeDefs
import IsaWitness.ModelIface.Step.Cycle.Internal.S3CallSub.Exc
import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.TakeException
import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.BtiEntryCtx
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Mem
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Exception
open IsaWitness.Std.UserView IsaWitness.Std.SimdAccess IsaWitness.Std.Cycle.Proof
namespace IsaWitness.ModelIface.Step.SveV1
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
variable [IsaWitness.ModelIface.Step.StepFacts]

def EntryAtSee (s : State) (idx : Int)
    (result : EStateM.Result (Sail.Error exception) State Unit) :=
  ∃ (t : State) (el : BitVec 2) (rec : ExceptionRecord),
    t.regs = Register.SEE.set idx s.regs ∧
    (el = EL1 ∨ (el = EL2 ∧ el2At t.regs = true) ∨ el = EL3) ∧
    EntryLivenessKindExt rec.exceptype ∧ rec.pavalid = false ∧
    result = AArch64_TakeException el rec t.regs._PC 0 t

theorem userAtSee {s t : State} {idx : Int} (step : Debug.Off s ∧ Debug.UserCtx s)
    (same : t.regs = Register.SEE.set idx s.regs) :
    Debug.UserCtx t ∧ haltedAt t.regs = false ∧ CatchQuiet t ∧
      (BttNotReset s.regs → BttNotReset t.regs) := by
  have quiet : CatchQuiet s := S3DcVa.catchQuiet_of_off step.1 rfl
  have halted := haltedAt_of_off step.1
  obtain ⟨a, b, c, d, e, f⟩ := step.2
  unfold CatchQuiet at *
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> rw [same]
  all_goals first | assumption | exact fun h => h

theorem btiHandoff (va : BitVec 52) {s t : State} {idx : Int} (step : Debug.Off s ∧ Debug.UserCtx s)
    (same : t.regs = Register.SEE.set idx s.regs) :
    EntryAtSee s idx (AArch64_BranchTargetException va t) := by
  have user := (userAtSee step same).1
  obtain ⟨next, entry, ⟨rec, hty, _, hpa, hNext⟩, frame, lead⟩ :=
    branchTargetException_handoff_with_record va t user.el0 user.noAArch32Above.2.2
  let target := undefTarget (el2Enabled t).1 ((Register.HCR_EL2.get t.regs).getLsbD 27)
  have levels : target = EL1 ∨ target = EL2 := by
    unfold target; rw [undefTarget_eq]; split <;> simp
  have hEl2 : target = EL2 → (el2Enabled t).1 = true := undefTarget_el2 _ _
  refine ⟨entry, target, rec, frame.1.trans same, ?_, .inl (.inl ?_), hpa, ?_⟩
  · rw [frame.1]
    rcases levels with h | h
    · exact .inl h
    · rw [SimdAccess.el2EnabledSites t user.noAArch32Above user.aa64el0] at hEl2
      exact .inr (.inl ⟨h, hEl2 h⟩)
  · simp [hty, EntryReportKind]
  · rw [lead, hNext, frame.1]

variable [IsaWitness.ModelIface.Arch.S3TakeExcSveSme.Facts]

theorem fpHandoff (target : BitVec 2) {s t : State} {idx : Int}
    (step : Debug.Off s ∧ Debug.UserCtx s)
    (same : t.regs = Register.SEE.set idx s.regs)
    (route : target = EL1 ∨ (target = EL2 ∧ el2At t.regs = true) ∨ target = EL3) :
    EntryAtSee s idx (AArch64_AdvSIMDFPAccessTrap target t) := by
  have user := (userAtSee step same).1
  obtain ⟨next, mid, ⟨rec, el, casesEl, pa, eq⟩, frame, lead⟩ :=
    S3CallSub.fpTrap_handoff target t user.noAArch32Above user.aa64el0 user.aarch64
  refine ⟨mid, el, rec, frame.1.trans same, ?_, .inl (.inl ?_), pa, ?_⟩
  · rw [frame.1]
    rcases casesEl with ⟨rfl, h, _⟩ | ⟨rfl, _⟩
    · exact .inr (.inl ⟨rfl, h⟩)
    · exact route
  · rcases casesEl with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [h, EntryReportKind]
  · rw [lead, eq, frame.1]

end IsaWitness.ModelIface.Step.SveV1
