/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.UserEndFrame
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleEpilogue
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Restore
/-!
# The register frame of `userEnd` (M1a P4b, D1746): proof

`userEnd = SPEPostExecution; userEndCore; SSAdvance-if-flagged` (`userEnd_eq_core`). With no
sample in flight `SPEPostExecution` returns its state (`spePost_idle_run`); `userEndCore` writes
the `userEndFp` locations one at a time; under the epilogue routing `SSAdvance` keeps the
registers (`CycleEndRoute.ssAdvance_off_at`). The invariant `EndKeep` carries location agreement
outside `userEndFp`, the step flag and the routing through each write, as `CycleEpilogue`'s
`endControl` does.
-/
variable [IsaWitness.ModelIface.Step.StepFacts]
  [lr : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Step.UserEndFrame (userEndFp)
namespace IsaWitness.Std.UserView.UserEndFrame
open IsaWitness.Std.UserView.StepInt
set_option autoImplicit false
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts
  (agree_refl agree_trans agree_of_restore)

/-- Agreement with `s` outside `userEndFp`, with the step flag and routing of `s`. -/
def EndKeep (s u : State) : Prop :=
  (∀ l : Loc, (∀ w ∈ userEndFp, w.overlaps l = false) → Agree [l] s.regs u.regs) ∧
  u.regs.ShouldAdvanceSS = s.regs.ShouldAdvanceSS ∧ (CycleEndRouting u ↔ CycleEndRouting s)

omit [IsaWitness.ModelIface.Step.StepFacts] in
theorem endKeep_refl (s : State) : EndKeep s s :=
  ⟨fun _ _ => agree_refl, rfl, Iff.rfl⟩

omit [IsaWitness.ModelIface.Step.StepFacts] in
private theorem agree_of_copy {l0 l : Loc} {a b : Regs} (hr : l0.copy a b = a)
    (h : l0.overlaps l = false) : Agree [l] a b :=
  agree_of_restore (fp := [l0]) (by simpa only [Footprint.restore, List.foldl_cons,
    List.foldl_nil] using hr) (fun w hw => by rw [List.mem_singleton.1 hw]; exact h)

omit [IsaWitness.ModelIface.Step.StepFacts] in
/-- One write to a `userEndFp` location keeps `EndKeep`. -/
theorem endKeep_step {s u v : State} {l0 : Loc} (h0 : l0 ∈ userEndFp) (hk : EndKeep s u)
    (hr : l0.copy u.regs v.regs = u.regs) (hss : v.regs.ShouldAdvanceSS = u.regs.ShouldAdvanceSS)
    (hrt : CycleEndRouting v ↔ CycleEndRouting u) : EndKeep s v :=
  ⟨fun l hl => agree_trans (hk.1 l hl) (agree_of_copy hr (hl l0 h0)),
    hss.trans hk.2.1, hrt.trans hk.2.2⟩

omit lr in
/-- Routing is read from locations `userEndFp` does not touch, so a write keeps it (by
definitional unfolding through `cycleEndRouting_iff`). -/
theorem routing_iff {u v : State}
    (h : (featureAt v.regs .FEAT_RME = false ∧ haveEL v.regs EL3 = true ∧
      _get_SCR_EL3_Type_NS (Register.SCR_EL3.get v.regs) = 1#1 ∧ noAArch32Above v.regs ∧
      featureAt v.regs .FEAT_AA64EL0 = true ∧ (v.regs.PSTATE.EL = EL2 → el2At v.regs = true) ∧
      _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get v.regs) = 0#1) =
     (featureAt u.regs .FEAT_RME = false ∧ haveEL u.regs EL3 = true ∧
      _get_SCR_EL3_Type_NS (Register.SCR_EL3.get u.regs) = 1#1 ∧ noAArch32Above u.regs ∧
      featureAt u.regs .FEAT_AA64EL0 = true ∧ (u.regs.PSTATE.EL = EL2 → el2At u.regs = true) ∧
      _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get u.regs) = 0#1)) :
    CycleEndRouting v ↔ CycleEndRouting u := by
  rw [cycleEndRouting_iff, cycleEndRouting_iff, h]

private theorem itAdvance_keep {s : State} (u : State) (hk : EndKeep s u) :
    Runs (AArch32_ITAdvance ()) u (fun _ t => EndKeep s t) := by
  unfold AArch32_ITAdvance
  refine Runs.bind ⟨u.regs.PSTATE, u, rfl, ?_⟩
  apply Runs.ite
  · intro _
    exact ⟨(), _, rfl, endKeep_step (l0 := .pstate .IT) (by decide) hk
      (by obtain ⟨⟨⟩⟩ := u; rfl) rfl (routing_iff rfl)⟩
  · intro _
    exact ⟨(), _, rfl, endKeep_step (l0 := .pstate .IT) (by decide) hk
      (by obtain ⟨⟨⟩⟩ := u; rfl) rfl (routing_iff rfl)⟩

private def coreAdvance : SailM Unit := do
  let advance ← readReg Register.ShouldAdvanceIT
  if advance then AArch32_ITAdvance () else pure ()
  let _ ← readReg Register.ShouldAdvanceSS
  pure ()

private theorem coreAdvance_keep {s : State} (u : State) (hk : EndKeep s u) :
    Runs coreAdvance u (fun _ t => EndKeep s t) := by
  unfold coreAdvance
  refine Runs.bind ⟨u.regs.ShouldAdvanceIT, u, rfl, ?_⟩
  apply Runs.ite
  · intro _
    refine Runs.bind ?_
    exact Runs.mono (itAdvance_keep u hk) fun _ t k =>
      Runs.bind ⟨t.regs.ShouldAdvanceSS, t, rfl, Runs.pure k⟩
  · intro _
    simpa only [pure_bind] using
      (Runs.bind ⟨u.regs.ShouldAdvanceSS, u, rfl, Runs.pure (P := fun _ t => EndKeep s t) hk⟩ :
        Runs (readReg Register.ShouldAdvanceSS >>= fun _ => pure ()) u (fun _ t => EndKeep s t))

private def corePC : SailM Unit := do
  writeReg Register.BTypeNext 0#2
  let tookBranch ← readReg Register.__BranchTaken
  if !tookBranch then
    let pc ← readReg Register._PC
    let bytes ← ThisInstrLength ()
    writeReg Register._PC (Sail.BitVec.extractLsb (BitVec.addInt pc (fdiv_int bytes 8)) 63 0)
  else pure ()
  coreAdvance

private theorem corePC_keep {s : State} (u : State) (hk : EndKeep s u) :
    Runs corePC u (fun _ t => EndKeep s t) := by
  let start : State := {u with regs := {u.regs with BTypeNext := 0#2}}
  have k1 : EndKeep s start := endKeep_step (l0 := .field .BTypeNext) (by decide) hk
    (by obtain ⟨⟨⟩⟩ := u; rfl) rfl (routing_iff rfl)
  unfold corePC
  refine Runs.bind ⟨(), start, rfl, ?_⟩
  refine Runs.bind ⟨start.regs.__BranchTaken, start, rfl, ?_⟩
  apply Runs.ite
  · intro _
    let bits : Int := if start.regs.__ThisInstrEnc == __InstrEnc.__T16 then 16 else 32
    let va : BitVec 64 :=
      Sail.BitVec.extractLsb (BitVec.addInt start.regs._PC (fdiv_int bits 8)) 63 0
    let v : State := {start with regs := {start.regs with _PC := va}}
    have k2 : EndKeep s v := endKeep_step (l0 := .field ._PC) (by decide) k1
      (by obtain ⟨⟨⟩⟩ := u; rfl) rfl (routing_iff rfl)
    refine Runs.bind ⟨start.regs._PC, start, rfl, ?_⟩
    refine Runs.bind ⟨bits, start, rfl, ?_⟩
    exact Runs.bind ⟨(), v, rfl, coreAdvance_keep v k2⟩
  · intro _
    simpa only [pure_bind] using coreAdvance_keep start k1

omit [IsaWitness.ModelIface.Step.StepFacts] lr in
private theorem ig_copy (r : Regs) :
    (Loc.bBool .InGuardedPage).copy r (Register.InGuardedPage.set false r) = r := by
  obtain ⟨⟩ := r
  simp only [Loc.copy, Register.InGuardedPage]
  congr 1
  funext k
  simp only [RegMap.set]
  by_cases hk : k = .InGuardedPage <;> simp_all

private theorem userEndCore_keep (s : State) :
    Runs userEndCore s (fun _ t => EndKeep s t) := by
  let start : State := {s with regs := Register.InGuardedPage.set false s.regs}
  have k1 : EndKeep s start := endKeep_step (l0 := .bBool .InGuardedPage) (by decide)
    (endKeep_refl s) (ig_copy s.regs) rfl (routing_iff rfl)
  unfold userEndCore
  refine Runs.bind ⟨(), start, rfl, ?_⟩
  refine Runs.bind ⟨_, start, rfl, ?_⟩
  apply Runs.ite
  · intro _
    let t : State := {start with regs := {start.regs with PSTATE :=
      {start.regs.PSTATE with BTYPE := start.regs.BTypeNext}}}
    have k2 : EndKeep s t := endKeep_step (l0 := .pstate .BTYPE) (by decide) k1
      (by obtain ⟨⟨⟩⟩ := s; rfl) rfl (routing_iff rfl)
    exact Runs.bind ⟨(), t, rfl, corePC_keep t k2⟩
  · intro _
    exact corePC_keep start k1

variable [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts]

/-- **E1 UserEndFrame.** `userEnd` keeps `EndKeep`. -/
theorem userEnd_endKeep (s t : State) (idle : Register.SPESampleInFlight.get s.regs = false)
    (route : s.regs.ShouldAdvanceSS = true → CycleEndRouting s)
    (h0 : IsaWitness.Std.UserView.userEnd s = .ok () t) : EndKeep s t := by
  have h : StepInt.userEnd s = .ok () t := h0
  rw [userEnd_eq_core] at h
  obtain ⟨v, u, core, k⟩ := userEndCore_keep s
  cases v
  have read : (readReg Register.ShouldAdvanceSS : SailM Bool) u = .ok u.regs.ShouldAdvanceSS u :=
    rfl
  simp only [bind, EStateM.bind, Debug.Off.spePost_idle_run s idle, core, read] at h
  split at h
  · rename_i hss
    have rt : CycleEndRouting u := k.2.2.2 (route (k.2.1.symm.trans hss))
    obtain ⟨noRme, has3, ns, h32, h64, el2, off⟩ := (cycleEndRouting_iff u).1 rt
    obtain ⟨value, u', adv, eq⟩ :=
      CycleEndRoute.ssAdvance_off_at u noRme has3 ns h32 h64 el2 off
    rw [adv] at h
    cases h
    refine ⟨fun l hl => ?_, ?_, ?_⟩
    · rw [eq]; exact k.1 l hl
    · rw [eq]; exact k.2.1
    · rw [cycleEndRouting_iff, eq, ← cycleEndRouting_iff]; exact k.2.2
  · cases h
    exact k

/-- The `Step.UserEndFrame.Facts` field. -/
theorem userEnd_agree_pf (s t : State) (idle : Register.SPESampleInFlight.get s.regs = false)
    (step : Register.ShouldAdvanceSS.get s.regs = true →
      featureAt s.regs .FEAT_RME = false ∧ haveEL s.regs EL3 = true ∧
      _get_SCR_EL3_Type_NS (Register.SCR_EL3.get s.regs) = 1#1 ∧ noAArch32Above s.regs ∧
      featureAt s.regs .FEAT_AA64EL0 = true ∧ (s.regs.PSTATE.EL = EL2 → el2At s.regs = true) ∧
      _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1)
    (h : IsaWitness.Std.UserView.userEnd s = .ok () t) (l : Loc)
    (hl : ∀ w ∈ userEndFp, w.overlaps l = false) :
    Agree [l] s.regs t.regs :=
  (userEnd_endKeep s t idle (fun hss => (cycleEndRouting_iff s).2 (step hss)) h).1 l hl

end IsaWitness.Std.UserView.UserEndFrame
