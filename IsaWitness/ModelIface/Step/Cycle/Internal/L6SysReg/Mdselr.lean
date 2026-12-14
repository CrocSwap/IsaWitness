/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.L6SysReg.Base
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.MsrNoMeTactic
import IsaWitness.ModelIface.Step.Fetch.Internal.ArchFactsProof.C2a

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.Debug IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Step.S3DcVa

namespace IsaWitness.ModelIface.Step.SysReg.Projected
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
  [hFC : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
  [hCfg : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [hES : IsaWitness.ModelIface.Step.S3ExecSet.Facts]

/-- The debug-count locations `C27cEnsureDebugConfig` may write. -/
def dbgCountLocs : List Loc :=
  [.bInt .NUM_BREAKPOINTS, .bInt .NUM_WATCHPOINTS, .bInt .__num_ctx_breakpoints]

/-- The locations `DebugResourcesWellFormed` reads. -/
def dbgCfgLocs : List Loc := dbgCountLocs ++ [.field .FeatureImpl]

private def dbgSet (r : Regs) (v1 v2 v3 : Int) : Regs :=
  { r with
    bank_Int := RegMap.set (RegMap.set (RegMap.set r.bank_Int .NUM_BREAKPOINTS v1)
      .NUM_WATCHPOINTS v2) .__num_ctx_breakpoints v3 }

private theorem dbgSet_self (r : Regs) :
    dbgSet r (r.bank_Int .NUM_BREAKPOINTS) (r.bank_Int .NUM_WATCHPOINTS)
      (r.bank_Int .__num_ctx_breakpoints) = r := by
  cases r
  simp only [dbgSet]; congr 1; funext j
  by_cases h1 : j = .__num_ctx_breakpoints <;> by_cases h2 : j = .NUM_WATCHPOINTS <;>
    by_cases h3 : j = .NUM_BREAKPOINTS <;> simp_all [RegMap.set]

private theorem dbgSet_dbgSet (r : Regs) (a1 a2 a3 b1 b2 b3 : Int) :
    dbgSet (dbgSet r a1 a2 a3) b1 b2 b3 = dbgSet r b1 b2 b3 := by
  cases r
  simp only [dbgSet]; congr 1; funext j
  by_cases h1 : j = .__num_ctx_breakpoints <;> by_cases h2 : j = .NUM_WATCHPOINTS <;>
    by_cases h3 : j = .NUM_BREAKPOINTS <;> simp_all [RegMap.set]

private theorem dbgSet_frames (v1 v2 v3 : Int) :
    Footprint.Frames dbgCountLocs (fun r => dbgSet r v1 v2 v3) := by
  intro r; cases r
  simp only [dbgCountLocs, dbgSet, Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy]
  congr 1; funext j
  by_cases h1 : j = .__num_ctx_breakpoints <;> by_cases h2 : j = .NUM_WATCHPOINTS <;>
    by_cases h3 : j = .NUM_BREAKPOINTS <;> simp_all [RegMap.set]

private theorem dbg_disj_rd :
    ∀ k ∈ S3Narrow.branchReads ++ readyEqLocs,
      ∀ l ∈ dbgCountLocs, LocAlg.overlap k l = false := by decide +kernel

private theorem dbg_disj_tr :
    ∀ k ∈ ArchFacts.translationControlLocs,
      ∀ l ∈ dbgCountLocs, LocAlg.overlap k l = false := by decide +kernel

private def FR {α : Type} (m : SailM α) : Prop := ∀ s,
  match m s with
  | .ok _ t => t.mem = s.mem ∧ t.tags = s.tags ∧ ∃ v1 v2 v3, t.regs = dbgSet s.regs v1 v2 v3
  | .error (.User _) _ => False
  | .error _ _ => True

private theorem fr_bind {α β : Type} {a : SailM α} {k : α → SailM β}
    (ha : FR a) (hk : ∀ v, FR (k v)) : FR (a >>= k) := by
  intro s
  have h1 := ha s
  rcases ea : a s with ⟨v, t⟩ | ⟨e, t⟩ <;> rw [ea] at h1
  · have h2 := hk v t
    have eq : (a >>= k) s = k v t := by
      show EStateM.bind a k s = k v t; simp only [EStateM.bind, ea]
    rw [eq]
    rcases eb : k v t with ⟨w, u⟩ | ⟨e', u⟩ <;> rw [eb] at h2
    · obtain ⟨m1, t1, a1, a2, a3, r1⟩ := h1
      obtain ⟨m2, t2, b1, b2, b3, r2⟩ := h2
      refine ⟨m2.trans m1, t2.trans t1, b1, b2, b3, ?_⟩
      rw [r2, r1, dbgSet_dbgSet]
    · cases e' <;> exact h2
  · have eq : (a >>= k) s = .error e t := by
      show EStateM.bind a k s = _; simp only [EStateM.bind, ea]
    rw [eq]; cases e <;> exact h1

private theorem fr_of_same {α : Type} {m : SailM α}
    (h : ∀ s, ∃ v t, m s = .ok v t ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags) :
    FR m := by
  intro s
  obtain ⟨v, t, e, hr, hm, ht⟩ := h s
  rw [e]
  exact ⟨hm, ht, _, _, _, hr.trans (dbgSet_self s.regs).symm⟩

private theorem fr_pure {α : Type} (a : α) : FR (pure a : SailM α) :=
  fr_of_same fun _ => ⟨_, _, rfl, rfl, rfl, rfl⟩
private theorem fr_readReg {α : Type} (r : RegisterRef Regs α) : FR (readReg r : SailM α) :=
  fr_of_same fun _ => ⟨_, _, rfl, rfl, rfl, rfl⟩
private theorem fr_occLabel (n : Nat) : FR (ArmFull.occLabel n : SailM ChoiceLabel) :=
  fr_of_same fun _ => ⟨_, _, rfl, rfl, rfl, rfl⟩
private theorem fr_chooseAt (q : Sail.Primitive) (l : ChoiceLabel) :
    FR (PreSail.chooseAt q l : SailM q.reflect) :=
  fr_of_same fun _ => ⟨_, _, rfl, rfl, rfl, rfl⟩
private theorem fr_assert (b : Bool) (msg : String) : FR (ArmFull.assert b msg) := by
  cases b
  · intro s; trivial
  · exact fr_pure ()
private theorem fr_ite {α : Type} (c : Prop) [Decidable c] {p q : SailM α}
    (hp : FR p) (hq : FR q) : FR (if c then p else q) := by
  split <;> assumption
private theorem fr_range (l : ChoiceLabel) (lo hi : Int) :
    FR (ArmFull.undefined_range_at l lo hi : SailM Int) := by
  unfold ArmFull.undefined_range_at PreSail.undefined_range_at
  split
  · exact fr_bind (fr_chooseAt _ _) fun _ => fr_pure _
  · intro s; trivial
private theorem fr_map {α β : Type} (f : α → β) {a : SailM α} (ha : FR a) : FR (f <$> a) := by
  intro s; have h := ha s
  change match EStateM.map f a s with
    | .ok _ t => t.mem = s.mem ∧ t.tags = s.tags ∧ ∃ v1 v2 v3, t.regs = dbgSet s.regs v1 v2 v3
    | .error (.User _) _ => False
    | .error _ _ => True
  unfold EStateM.map
  rcases ea : a s with ⟨v, t⟩ | ⟨e, t⟩ <;> rw [ea] at h
  · exact h
  · cases e <;> exact h

private theorem fr_write_bp (v : Int) : FR (writeReg Register.NUM_BREAKPOINTS v : SailM PUnit) := by
  intro s; rcases s with ⟨r, _, _, _, _, _, _, _⟩
  refine ⟨rfl, rfl, v, r.bank_Int .NUM_WATCHPOINTS, r.bank_Int .__num_ctx_breakpoints, ?_⟩
  cases r; dsimp only [dbgSet, Register.NUM_BREAKPOINTS, Regs.ref_Int]
  congr 1; funext j
  by_cases h1 : j = .__num_ctx_breakpoints <;> by_cases h2 : j = .NUM_WATCHPOINTS <;>
    by_cases h3 : j = .NUM_BREAKPOINTS <;> simp_all [RegMap.set]

private theorem fr_write_wp (v : Int) : FR (writeReg Register.NUM_WATCHPOINTS v : SailM PUnit) := by
  intro s; rcases s with ⟨r, _, _, _, _, _, _, _⟩
  refine ⟨rfl, rfl, r.bank_Int .NUM_BREAKPOINTS, v, r.bank_Int .__num_ctx_breakpoints, ?_⟩
  cases r; dsimp only [dbgSet, Register.NUM_WATCHPOINTS, Regs.ref_Int]
  congr 1; funext j
  by_cases h1 : j = .__num_ctx_breakpoints <;> by_cases h2 : j = .NUM_WATCHPOINTS <;>
    by_cases h3 : j = .NUM_BREAKPOINTS <;> simp_all [RegMap.set]

private theorem fr_write_ctx (v : Int) :
    FR (writeReg Register.__num_ctx_breakpoints v : SailM PUnit) := by
  intro s; rcases s with ⟨r, _, _, _, _, _, _, _⟩
  refine ⟨rfl, rfl, r.bank_Int .NUM_BREAKPOINTS, r.bank_Int .NUM_WATCHPOINTS, v, ?_⟩
  cases r; dsimp only [dbgSet, Register.__num_ctx_breakpoints, Regs.ref_Int]
  congr 1; funext j
  by_cases h1 : j = .__num_ctx_breakpoints <;> by_cases h2 : j = .NUM_WATCHPOINTS <;>
    by_cases h3 : j = .NUM_BREAKPOINTS <;> simp_all [RegMap.set]

local macro "fr_step" : tactic => `(tactic| first
  | with_reducible exact fr_pure _ | with_reducible exact fr_readReg _
  | with_reducible exact fr_occLabel _ | with_reducible exact fr_chooseAt _ _
  | with_reducible exact fr_assert _ _ | with_reducible exact fr_range _ _ _
  | with_reducible exact fr_write_bp _ | with_reducible exact fr_write_wp _
  | with_reducible exact fr_write_ctx _
  | with_reducible refine fr_map _ ?_
  | with_reducible refine fr_bind ?_ fun _ => ?_
  | with_reducible refine fr_ite _ ?_ ?_)

private theorem fr_c27c : FR (C27cEnsureDebugConfig ()) := by
  unfold C27cEnsureDebugConfig Havev8p9Debug HaveAArch32EL IsFeatureImplemented
  iterate 120 (all_goals (try fr_step))

private theorem c27c_ok (s : State) (h0 : s.regs.PSTATE.EL = 0#2) (h1 : s.regs.PSTATE.nRW = 0#1)
    (hd : DebugResourcesWellFormed s.regs) :
    ∃ t v1 v2 v3, C27cEnsureDebugConfig () s = .ok () t ∧ t.mem = s.mem ∧ t.tags = s.tags ∧
      t.regs = dbgSet s.regs v1 v2 v3 ∧ DebugResourcesWellFormed t.regs := by
  have k := UserView.Decode.ksd_c27cEnsureDebugConfig s h0 h1 hd
  have f := fr_c27c s
  rcases e : C27cEnsureDebugConfig () s with ⟨⟨⟩, t⟩ | ⟨err, t⟩ <;> rw [e] at k f
  · obtain ⟨hm, ht, v1, v2, v3, hr⟩ := f
    exact ⟨t, v1, v2, v3, rfl, hm, ht, hr, k.2⟩
  · cases err <;> simp_all

private def isNotDbgAtom : Atom → Bool
  | .sysInt k _ => k != .NUM_BREAKPOINTS && k != .NUM_WATCHPOINTS && k != .__num_ctx_breakpoints
  | _ => true

private theorem atom_holds_dbgSet (a : Atom) (ha : isNotDbgAtom a = true)
    (r : Regs) (v1 v2 v3 : Int) :
    a.holds (dbgSet r v1 v2 v3) = a.holds r := by
  cases a with
  | sysInt k v =>
    simp only [isNotDbgAtom, Bool.and_eq_true, bne_iff_ne] at ha
    obtain ⟨⟨h1, h2⟩, h3⟩ := ha
    simp only [Atom.holds, dbgSet, RegMap.set, h1, h2, h3, ↓reduceIte]
  | _ => rfl

private theorem kernelAtoms_not_dbg :
    ∀ a ∈ kernelMaintainedCfgAtoms, isNotDbgAtom a = true := by decide

private theorem execW_of_dbgSet {sX s t : State} {v1 v2 v3 : Int} (h : ExecW sX s)
    (hr : t.regs = dbgSet s.regs v1 v2 v3)
    (hm : t.mem = s.mem) (ht : t.tags = s.tags) : ExecW sX t := by
  let g : Regs → Regs := fun r => dbgSet r v1 v2 v3
  have hFr : Footprint.Frames dbgCountLocs g := dbgSet_frames v1 v2 v3
  obtain ⟨hCER, hEF, hKmc, hIT, hCfg, hTI⟩ := h
  let s1 : State := { s with regs := g s.regs }
  have hCER' : CycleExecReady s1 :=
    hES.cycleExecReady_frames_value dbgCountLocs g hFr s dbg_disj_rd hCER.1.btt hCER
  have hCfg' : ∀ va, Translate.cfgAt s1 va = Translate.cfgAt sX va :=
    fun va => by
      have hag : Agree ArchFacts.translationControlLocs s.regs (g s.regs) :=
        hES.agree_of_disjoint hFr dbg_disj_tr s.regs
      exact (ArchFacts.cfgAtControlLocal s _ va hag).trans (hCfg va)
  have hKmc' : KernelMaintainedCfg t.regs := by
    rw [hr]
    exact ⟨fun a ha => by
      rw [atom_holds_dbgSet a (kernelAtoms_not_dbg a ha)]; exact hKmc.atoms a ha,
      hKmc.edscrNonDebug, hKmc.mair, hKmc.e0pd1⟩
  have hTI' : Cycle.TakenInv sX t := by
    obtain ⟨h1, h2, h3, h4⟩ := hTI
    exact ⟨ht.trans h1, fun a ha => h2 a (hm ▸ ha),
      fun va c acc hc d hd => by
        have hmo : Translate.memOf t = Translate.memOf s := by unfold Translate.memOf; rw [hm]
        rw [hmo]; exact h3 va c acc hc d hd,
      fun a ha => by rw [hm]; exact h4 a ha⟩
  have hr1 : t.regs = s1.regs := hr
  have hTI1 : Cycle.TakenInv s1 s1 :=
    ⟨rfl, fun _ h => absurd rfl h,
     fun _ _ _ _ _ _ => ⟨fun _ _ _ => rfl, fun h => h, fun _ => rfl, Or.inr rfl⟩,
     fun _ ha => ha⟩
  have hTI1t : Cycle.TakenInv s1 t :=
    ⟨ht, fun _ h => absurd (hm ▸ rfl) h, fun _ _ _ _ _ _ => by
      have hmo : Translate.memOf t = Translate.memOf s1 := by unfold Translate.memOf; rw [hm]
      rw [hmo]; exact ⟨fun _ _ _ => rfl, fun h => h, fun _ => rfl, Or.inr rfl⟩,
     fun _ ha => by rw [hm]; exact ha⟩
  have hI1 : ExecInvW [] s1 s1 :=
    ⟨⟨⟨hCER', hr1 ▸ (hr ▸ hEF), hr1 ▸ hKmc', hr1 ▸ (hr ▸ hIT), fun _ => rfl, hTI1⟩,
      fun l _ => LocAlg.copy_self l s1.regs⟩, rfl⟩
  have hCERt : CycleExecReady t := (sI_same_regs s1 t hr1 hTI1t hI1).1.1.1
  have hCfgt : ∀ va, Translate.cfgAt t va = Translate.cfgAt sX va := fun va => by
    have hag : Agree ArchFacts.translationControlLocs s1.regs t.regs := by
      intro l _; rw [hr1]; exact LocAlg.copy_self l _
    exact (ArchFacts.cfgAtControlLocal s1 t va hag).trans (hCfg' va)
  exact ⟨hCERt, hr ▸ hEF, hKmc', hr ▸ hIT, hCfgt, hTI'⟩

private theorem agreeAt_of_restore {W : Footprint} {a b : Regs} {l : Loc}
    (hd : ∀ l' ∈ W, LocAlg.overlap l l' = false) (h : Footprint.restore W a b = a) :
    LocAlg.AgreeAt l b a := by
  unfold LocAlg.AgreeAt
  calc l.copy b a = l.copy b (Footprint.restore W a b) := by rw [h]
    _ = Footprint.restore W a (l.copy b b) := LocAlg.copy_restore_comm hd _ _ _
    _ = a := by rw [LocAlg.copy_self, h]

theorem dbgWF_transport {W : Footprint} {a b : Regs}
    (hW : ∀ k ∈ dbgCfgLocs, ∀ l ∈ W, LocAlg.overlap k l = false)
    (h : Footprint.restore W a b = a) (hd : DebugResourcesWellFormed a) :
    DebugResourcesWellFormed b := by
  have e1 := agreeAt_of_restore (l := .bInt .NUM_BREAKPOINTS) (hW _ (by decide)) h
  have e2 := agreeAt_of_restore (l := .bInt .NUM_WATCHPOINTS) (hW _ (by decide)) h
  have e3 := agreeAt_of_restore (l := .bInt .__num_ctx_breakpoints) (hW _ (by decide)) h
  have e4 := agreeAt_of_restore (l := .field .FeatureImpl) (hW _ (by decide)) h
  unfold LocAlg.AgreeAt at e1 e2 e3 e4
  have w4 : b.FeatureImpl = a.FeatureImpl := by
    have := congrArg (fun q : Regs => q.FeatureImpl) e4
    simp only [Loc.copy] at this; exact this
  have w1 : Register.NUM_BREAKPOINTS.get b = Register.NUM_BREAKPOINTS.get a := by
    have := congrArg (fun q : Regs => q.bank_Int .NUM_BREAKPOINTS) e1
    simp only [Loc.copy, RegMap.set, ↓reduceIte] at this; exact this
  have w2 : Register.NUM_WATCHPOINTS.get b = Register.NUM_WATCHPOINTS.get a := by
    have := congrArg (fun q : Regs => q.bank_Int .NUM_WATCHPOINTS) e2
    simp only [Loc.copy, RegMap.set, ↓reduceIte] at this; exact this
  have w3 : Register.__num_ctx_breakpoints.get b = Register.__num_ctx_breakpoints.get a := by
    have := congrArg (fun q : Regs => q.bank_Int .__num_ctx_breakpoints) e3
    simp only [Loc.copy, RegMap.set, ↓reduceIte] at this; exact this
  have hl : debugCountLimit b = debugCountLimit a := by
    unfold debugCountLimit
    rw [featureAt_congr w4 .FEAT_Debugv8p9, featureAt_congr w4 .FEAT_AA32EL1]
  unfold DebugResourcesWellFormed at hd ⊢
  simp only [hl, w1, w2, w3]; exact hd

/-- Pure SameRMT predicate on `ExecW sX`. -/
def Pw (sX : State) {α : Type} (m : SailM α) : Prop :=
  ∀ s, ExecW sX s → ∃ v t, m s = .ok v t ∧
    ExecW sX t ∧ t.regs.PSTATE = s.regs.PSTATE ∧ t.regs.FeatureImpl = s.regs.FeatureImpl ∧ projRegs
      t = projRegs s

private theorem pw_of_same {sX : State} {α : Type} {m : SailM α}
    (h : ∀ s, ExecW sX s → ∃ v t, m s = .ok v t ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags) : Pw sX m := by
  intro s hs
  obtain ⟨v, t, e, hr, hm, ht⟩ := h s hs
  refine ⟨v, t, e, ?_, by rw [hr], by rw [hr], by unfold projRegs; rw [hr]⟩
  exact execW_of_dbgSet hs (hr.trans (dbgSet_self s.regs).symm) hm ht

private theorem pw_pure {sX : State} {α : Type} (a : α) : Pw sX (pure a : SailM α) :=
  pw_of_same fun s _ => ⟨a, s, rfl, rfl, rfl, rfl⟩
private theorem pw_readReg {sX : State} {α : Type} (r : RegisterRef Regs α) :
    Pw sX (readReg r : SailM α) :=
  pw_of_same fun s _ => ⟨_, s, rfl, rfl, rfl, rfl⟩
private theorem pw_occLabel {sX : State} (n : Nat) : Pw sX (ArmFull.occLabel n : SailM ChoiceLabel)
  :=
  pw_of_same fun s _ => ⟨_, _, rfl, rfl, rfl, rfl⟩
private theorem pw_chooseAt {sX : State} (q : Sail.Primitive) (l : ChoiceLabel) :
    Pw sX (PreSail.chooseAt q l : SailM q.reflect) :=
  pw_of_same fun s _ => ⟨_, _, rfl, rfl, rfl, rfl⟩
private theorem pw_haveEL {sX : State} (el : BitVec 2) : Pw sX (HaveEL el) :=
  pw_of_same fun s _ => ⟨_, _, Regime.haveEL_run el s, rfl, rfl, rfl⟩
private theorem pw_el2Enabled {sX : State} : Pw sX (EL2Enabled ()) :=
  pw_of_same fun s hs =>
    ps_el2Enabled (W := []) s
      ⟨⟨⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, fun _ => rfl,
        ⟨rfl, fun _ h => absurd rfl h,
         fun _ _ _ _ _ _ => ⟨fun _ _ _ => rfl, fun h => h, fun _ => rfl, Or.inr rfl⟩,
         fun _ ha => ha⟩⟩,
        fun l _ => LocAlg.copy_self l s.regs⟩, rfl⟩

private theorem pw_bind {sX : State} {α β : Type} {a : SailM α} {k : α → SailM β}
    (ha : Pw sX a) (hk : ∀ v, Pw sX (k v)) : Pw sX (a >>= k) := by
  intro s hs
  obtain ⟨v, t, e1, hEt, hp1, hf1, eq1⟩ := ha s hs
  obtain ⟨w, u, e2, hEu, hp2, hf2, eq2⟩ := hk v t hEt
  refine ⟨w, u, ?_, hEu, hp2.trans hp1, hf2.trans hf1, eq2.trans eq1⟩
  change EStateM.bind a k s = _; unfold EStateM.bind; rw [e1]; exact e2

private theorem pw_ite {sX : State} {α : Type} (c : Prop) [Decidable c] {a b : SailM α}
    (ha : Pw sX a) (hb : Pw sX b) : Pw sX (if c then a else b) := by
  split <;> assumption

private theorem pw_range {sX : State} (l : ChoiceLabel) (lo hi : Int) (h : lo ≤ hi) :
    Pw sX (ArmFull.undefined_range_at l lo hi : SailM Int) := by
  unfold ArmFull.undefined_range_at PreSail.undefined_range_at
  simp only [h, ↓reduceIte]
  exact pw_bind (pw_chooseAt _ _) fun _ => pw_pure _

private theorem pw_map {sX : State} {α β : Type} (f : α → β) {a : SailM α} (ha : Pw sX a) :
    Pw sX (f <$> a) := by
  intro s hs
  obtain ⟨v, t, e, hEt, hp, hf⟩ := ha s hs
  refine ⟨f v, t, ?_, hEt, hp, hf⟩
  change EStateM.map f a s = _; unfold EStateM.map; rw [e]

local macro "pw_step" : tactic => `(tactic| first
  | with_reducible exact pw_pure _ | with_reducible exact pw_readReg _
  | with_reducible exact pw_occLabel _ | with_reducible exact pw_chooseAt _ _
  | with_reducible exact pw_el2Enabled | with_reducible exact pw_haveEL _
  | exact pw_range _ _ _ (by omega)
  | exact pw_range _ _ _ (Int.ediv_nonneg (Int.natCast_nonneg _) (by decide))
  | with_reducible refine pw_map _ ?_
  | with_reducible refine pw_bind ?_ fun _ => ?_
  | with_reducible refine pw_ite _ ?_ ?_
  | exact pw_pure _)

private theorem pw_use {sX s u : State} {α : Type} {m : SailM α}
    (hEu : ExecW sX u) (hp : u.regs.PSTATE = s.regs.PSTATE)
    (hf : u.regs.FeatureImpl = s.regs.FeatureImpl) (eq : projRegs u = projRegs s) (hm : Pw sX m) :
    ∃ v w, m u = .ok v w ∧ ExecW sX w ∧
      w.regs.PSTATE = s.regs.PSTATE ∧ w.regs.FeatureImpl = s.regs.FeatureImpl ∧ projRegs w =
        projRegs s := by
  obtain ⟨v, w, ew, hEw, hpw, hfw, eqw⟩ := hm u hEu
  exact ⟨v, w, ew, hEw, hpw.trans hp, hfw.trans hf, eqw.trans eq⟩

theorem effectiveMDSELR_ok {sX s : State} (hE : ExecW sX s)
    (hd : DebugResourcesWellFormed s.regs) :
    ∃ v t, EffectiveMDSELR_EL1_BANK () s = .ok v t ∧
      ExecW sX t ∧ t.regs.PSTATE = s.regs.PSTATE ∧ t.regs.FeatureImpl = s.regs.FeatureImpl ∧
        projRegs t = projRegs s := by
  have hU := hE.1.1.user
  unfold EffectiveMDSELR_EL1_BANK
  rw [UserView.Decode.numBreakpoints_eq, UserView.Decode.numWatchpoints_eq]
  unfold getNumBreakpoints getNumWatchpoints
  simp only [bind_assoc]
  obtain ⟨t, a1, a2, a3, e1, m1, t1, r1, d1⟩ := c27c_ok s hU.el0 hU.aarch64 hd
  have p1 : t.regs.PSTATE = s.regs.PSTATE := by rw [r1]; rfl
  have hf1 : t.regs.FeatureImpl = s.regs.FeatureImpl := by rw [r1]; rfl
  rw [Regime.bind_okS e1, Regime.bind_okS (show (readReg Register.NUM_BREAKPOINTS : SailM Int) t =
    .ok (Register.NUM_BREAKPOINTS.get t.regs) t from rfl)]
  have hEt : ExecW sX t := execW_of_dbgSet hE r1 m1 t1
  obtain ⟨u, b1, b2, b3, e2, m2, t2, r2, -⟩ :=
    c27c_ok t (by rw [p1]; exact hU.el0) (by rw [p1]; exact hU.aarch64) d1
  have p2 : u.regs.PSTATE = t.regs.PSTATE := by rw [r2]; rfl
  have hf2 : u.regs.FeatureImpl = t.regs.FeatureImpl := by rw [r2]; rfl
  rw [Regime.bind_okS e2, Regime.bind_okS (show (readReg Register.NUM_WATCHPOINTS : SailM Int) u =
    .ok (Register.NUM_WATCHPOINTS.get u.regs) u from rfl)]
  have hEu : ExecW sX u := execW_of_dbgSet hEt r2 m2 t2
  refine pw_use hEu (p2.trans p1) (hf2.trans hf1) ?_ ?_
  · unfold projRegs; rw [r2,r1]; rfl
  iterate 60 (all_goals (try pw_step))

end IsaWitness.ModelIface.Step.SysReg.Projected
