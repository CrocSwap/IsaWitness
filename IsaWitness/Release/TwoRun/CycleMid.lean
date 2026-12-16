/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleFrame
public import IsaWitness.ModelIface.Step.Export.TwoRunCycle
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.RestoreAlg
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.Pmu
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.SpePre

/-!
# `Release.TwoRun.CycleMid`: pairing `userMid` (C6 piece 2a.3, D1678)

* `quiet_spair`: a step that is `Debug.Quiet` in both runs (it keeps memory, tags, events and
  the choice state, and changes only `CycleAmbient` registers) pairs with itself when nothing
  public overlaps `CycleAmbient`, given the OPEN premise `QuietChoicePair` (both runs end with
  equal occurrence counters and keep the state invariant). The PMU and SPE steps draw at
  occurrence labels on paths chosen by PMU / profiling configuration (`PMCR_EL0`, `MDCR_EL2`,
  `StatisticalProfilingEnabled`), as the interrupt poll does (`TpiChoicePair`).
* `userMid_spair`: `userMid .__A64 w` (same word `w` in both runs) pairs with itself.
  `__BranchTaken`, `__ExclusiveMonitorSet`, `__ThisInstrEnc` and `__ThisInstr` may stay public
  (same values); `__currentCond` (drawn) and `CycleAmbient` must be secret.
-/

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.TwoRun (midRest midRestFp midRest_frames midRest_agree
  condSet condFp cond_frames midState midCond userMid_run' midState_events)
set_option autoImplicit false

/-- OPEN premise: two `S`-low runs of `x` that both succeed end with equal occurrence counters and
keep the state invariant. -/
@[expose] def QuietChoicePair {α : Type} (S : SLab) (x : SailM α) : Prop :=
  ∀ (s s' t t' : State) (a b : α), SLow S s s' → x s = .ok a t → x s' = .ok b t' →
    t.choiceOcc = t'.choiceOcc ∧ S.sinv t ∧ S.sinv t'

/-- A step that is `Debug.Quiet` in both runs pairs with itself (`CycleAmbient` secret). -/
theorem quiet_spair [IsaWitness.ModelIface.ModelFacts.ForArch]
    [ra : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    {er : Event → Event} {S Se : SLab} {x : SailM Unit}
    (hq : ∀ s, S.sinv s → Debug.Quiet x s ())
    (hamb : ∀ l ∈ S.lab.pub, ∀ w ∈ CycleAmbient, w.overlaps l = false)
    (hinv : ∀ r r', S.lab.inv r → Footprint.restore CycleAmbient r r' = r → S.lab.inv r')
    (hocc : QuietChoicePair S x) :
    SPairM er S Se S Eq x x := by
  intro s s' h
  obtain ⟨t, e, hm, -, hev, hcs, hr⟩ := hq s h.2.1
  obtain ⟨t', e', hm', -, hev', hcs', hr'⟩ := hq s' h.2.2
  obtain ⟨ho, hi, hi'⟩ := hocc s s' t t' () () h e e'
  unfold SPairAt
  rw [e, e']
  refine ⟨rfl, SameObs.nil hev hev', ⟨?_, hi, hi'⟩⟩
  classical
  let g : Regs → Regs := fun r => if r = s.regs then t.regs else r
  let g' : Regs → Regs := fun r => if r = s'.regs then t'.regs else r
  have fr : Footprint.Frames CycleAmbient g := fun r => by
    dsimp only [g]; split
    · next he => subst he; exact hr
    · exact ra.restore_self _ r
  have fr' : Footprint.Frames CycleAmbient g' := fun r => by
    dsimp only [g']; split
    · next he => subst he; exact hr'
    · exact ra.restore_self _ r
  have hmem : ∀ pa, S.lab.pubMem pa → t.mem.get? pa = t'.mem.get? pa := by
    intro pa hp; rw [hm, hm']; exact h.1.mem pa hp
  have hch : t.choiceState = t'.choiceState := by rw [hcs, hcs']; exact h.1.choice
  refine ⟨?_, hch, ho, hmem, hinv _ _ h.1.inv hr, hinv _ _ h.1.inv' hr'⟩
  intro l hl
  have a := IsaWitness.Forms.TwoRun.agree_frames_pair fr fr' (hamb l hl)
    (IsaWitness.Forms.TwoRun.agree_one h.1.regs hl)
  simp only [g, g', ↓reduceIte] at a
  exact a l (List.mem_singleton_self l)

/-- `userMid .__A64 w` pairs with itself from every `SLow S` pair. -/
theorem userMid_spair [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Run.Facts]
    [hP : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
    [hS : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePre.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    {er : Event → Event} {S Se : SLab} (w : BitVec 32)
    (hemu : ∀ s, S.sinv s → Register.__emulator_termination_opcode.get s.regs = none)
    (hoff : ∀ s, S.sinv s → Debug.Off s) (huser : ∀ s, S.sinv s → Debug.UserCtx s)
    (hamb : ∀ l ∈ S.lab.pub, ∀ w ∈ CycleAmbient, w.overlaps l = false)
    (hinvQ : ∀ r r', S.lab.inv r → Footprint.restore CycleAmbient r r' = r → S.lab.inv r')
    (hpmu : QuietChoicePair S (PMUEvent PMU_EVENT_INST_SPEC))
    (hspe : QuietChoicePair S (SPEPreExecution ()))
    (hcond : ∀ l ∈ S.lab.pub, ∀ v ∈ condFp, v.overlaps l = false)
    (hrest : ∀ l ∈ S.lab.pub, l ∈ midRestFp ∨ ∀ v ∈ midRestFp, v.overlaps l = false)
    (hinvR : ∀ r, S.lab.inv r → S.lab.inv (midRest w r))
    (hinvC : ∀ r c, S.lab.inv r → S.lab.inv (condSet c r))
    (hsinvM : ∀ (u : State) (c : BitVec 4), S.sinv u → S.sinv (midState w u c)) :
    SPairM er S Se S Eq (userMid .__A64 w) (userMid .__A64 w) := by
  intro s s' h
  unfold SPairAt
  rw [userMid_run' w s (hemu s h.2.1), userMid_run' w s' (hemu s' h.2.2)]
  have hp : SPairAt er Se S Eq (PMUEvent PMU_EVENT_INST_SPEC) (PMUEvent PMU_EVENT_INST_SPEC)
      s s' :=
    quiet_spair (fun u hu => hP.pmu_quiet u (hoff u hu) (huser u hu) _) hamb hinvQ hpmu s s' h
  refine SPairAt.bind (W := Eq) hp (fun _ _ t t' _ ht => ?_)
  unfold SPairAt
  show SResRel er Se S Eq t t' (SPEPreExecution () (midState w t (midCond t)))
    (SPEPreExecution () (midState w t' (midCond t')))
  have h1 := IsaWitness.Forms.TwoRun.low_setRegs_pub (g := fun _ r => midRest w r)
    (g' := fun _ r => midRest w r) (fun _ => midRest_frames w) (fun _ => midRest_frames w)
    (fun u u' _ => midRest_agree w u.regs u'.regs)
    (fun l hl => (hrest l hl).imp id (fun hw => ⟨hl, hw⟩)) (fun _ h => h)
    (fun u h => hinvR _ h) (fun u h => hinvR _ h) t t' ht.1
  have h2 := IsaWitness.Forms.TwoRun.low_setRegs (g := fun _ r => condSet (midCond t) r)
    (g' := fun _ r => condSet (midCond t') r) (fun _ => cond_frames _) (fun _ => cond_frames _)
    (fun l hl => ⟨hl, hcond l hl⟩) (fun _ h => h) (fun u h => hinvC _ _ h)
    (fun u h => hinvC _ _ h) _ _ h1
  have h3 := Low.withOcc h2 (fun o => o.insert 7631 (o.getD 7631 0 + 1))
  have hX : SLow S (midState w t (midCond t)) (midState w t' (midCond t')) :=
    ⟨h3, hsinvM _ _ ht.2.1, hsinvM _ _ ht.2.2⟩
  have hq : SPairAt er Se S Eq (SPEPreExecution ()) (SPEPreExecution ())
      (midState w t (midCond t)) (midState w t' (midCond t')) :=
    quiet_spair (fun u hu => (hS.spePre_quiet u (hoff u hu))) hamb hinvQ hspe _ _ hX
  have ho : SameObs er t (midState w t (midCond t)) t' (midState w t' (midCond t')) :=
    SameObs.nil (midState_events _ _ _) (midState_events _ _ _)
  unfold SPairAt at hq
  exact SResRel.prefix ho hq

end IsaWitness.Release.TwoRun
