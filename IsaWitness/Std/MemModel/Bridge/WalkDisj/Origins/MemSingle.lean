/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.MemOps
public meta import Lean

@[expose] public noncomputable section
/-!
# D2731: `Orig OEL0 OEL0` for `AArch64_MemSingle_read__1` and `AArch64_MemSingle_set__1`

Parameterized by `SupplyTranslateEquiv` and the `Orig`/`MemReify` lemmas of their non-memory callees
(which `Origins/Gen.lean` supplies automatically in the cone).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.Translate
open IsaWitness.Std.Cycle
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.Thread
open IsaWitness.ModelIface.Arch.Interface.OriginsSupply

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
set_option autoImplicit false

/-- Predicate fixing the initial EL0 state `hs` alongside `OEL0`. -/
abbrev OEL0At (hs : State) : OPred := fun s m u => s = hs ∧ OEL0 s m u

theorem oel0At_of_oel0 {hs : State} {α : Type} {p : M α}
    (hp : Orig OEL0 OEL0 p) : Orig (OEL0At hs) (OEL0At hs) p :=
  ⟨hp.1, fun s m u hu hside => by
    rcases hu with ⟨rfl, ho⟩
    obtain ⟨hlog, hok, hid⟩ := hp.2 s m u ho hside
    exact ⟨hlog, fun a t ht => ⟨rfl, hok a t ht⟩, hid⟩⟩

theorem oel0At_of_oel0_off {hs : State} {B : OPred} {α : Type} {p : M α}
    (hp : Orig OTT OFF p) : Orig (OEL0At hs) B p :=
  orig_weaken p hp (fun _ _ _ h => oimp_ET _ _ _ h.2) (oimp_F B)

theorem oel0At_to_oel0 {hs : State} : OImp (OEL0At hs) OEL0 := fun _ _ _ h => h.2

theorem ors_at (hs : State) : ORS (OEL0At hs) (OEL0At hs) :=
  fun _ _ _ _ h hr => ⟨h.1, ors_EE _ _ _ _ h.2 hr⟩

theorem origClosedAt (hs : State) : ClosedCore (@Orig (OEL0At hs) (OEL0At hs)) where
  pure := fun a => orig_pure a (ors_at hs)
  bind := fun p f hp hf => orig_bind (OEL0At hs) p f hp hf
  throw := orig_throw
  chooseAt := fun q l => orig_chooseAt q l (ors_at hs)

theorem orig_physMemRead_at (desc : AddressDescriptor) (size : Nat) (accdesc : AccessDescriptor)
    (ti : Option TranslationInfo) (hs : State)
    (hbytes : ∀ a, desc.paddress.address.toNat ≤ a → a < desc.paddress.address.toNat + size →
      IsEl0ReadByte hs a) :
    Orig (OEL0At hs) (OEL0At hs) (PhysMemRead desc size accdesc ti) := by
  have h := orig_physMemRead_el0 desc size accdesc ti hs hbytes
  refine ⟨h.1, fun s m u hu hside => ?_⟩
  rcases hu with ⟨rfl, ho⟩
  obtain ⟨hlog, hok, hid⟩ := h.2 s m u ⟨rfl, ho⟩ hside
  exact ⟨hlog, fun a t ht => ⟨rfl, hok a t ht⟩, hid⟩

theorem orig_physMemWrite_at (desc : AddressDescriptor) (size : Nat) (accdesc : AccessDescriptor)
    (ti : Option TranslationInfo) (data : BitVec (8 * size)) (hs : State)
    (hnonTTW : ∀ u, AccessDescriptor_to_Access_kind accdesc ≠ .AK_ttw u)
    (hbytes : ∀ a, desc.paddress.address.toNat ≤ a → a < desc.paddress.address.toNat + size →
      OkWritePage hs a ∧ IsEl0ReadByte hs a) :
    Orig (OEL0At hs) (OEL0At hs) (PhysMemWrite desc size accdesc ti data) := by
  have h := orig_physMemWrite_el0 desc size accdesc ti data hs hnonTTW hbytes
  refine ⟨h.1, fun s m u hu hside => ?_⟩
  rcases hu with ⟨rfl, ho⟩
  obtain ⟨hlog, hok, hid⟩ := h.2 s m u ⟨rfl, ho⟩ hside
  exact ⟨hlog, fun a t ht => ⟨rfl, hok a t ht⟩, hid⟩

private theorem addInt_toNat_eq (pa : BitVec 56) (k : Nat) (hlt : pa.toNat + k < 2 ^ 56) :
    (BitVec.addInt pa (k : Int)).toNat = pa.toNat + k := by
  simp only [BitVec.addInt, BitVec.toNat_add, BitVec.toNat_ofInt]
  have hcast : ((k : Int) % (2 ^ 56 : Nat)).toNat = k := by omega
  rw [hcast, Nat.mod_eq_of_lt hlt]

private theorem addInt1_toNat_eq (pa : BitVec 56) (hlt : pa.toNat + 1 < 2 ^ 56) :
    (BitVec.addInt pa 1).toNat = pa.toNat + 1 := by
  simpa using addInt_toNat_eq pa 1 hlt

private theorem size_cases_of_assert (size : Nat)
    (h : ((size == 1) || ((size == 2) || ((size == 4) || ((size == 8) || (size == 16))))) = true) :
    size = 1 ∨ size = 2 ∨ size = 4 ∨ size = 8 ∨ size = 16 := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  omega

/-- `MemReify` closure for `IntRange.forIn'.loop`. -/
private theorem mr_intLoop {β : Type} (range : IntRange)
    (f : (i : Int) → i ∈ range → β → M (ForInStep β))
    (hmr : ∀ i h b, MemReify (f i h b)) :
    ∀ (b : β) (i : Int) (hs : (i - range.start) % range.step = 0),
      MemReify (IntRange.forIn'.loop range f b i hs) := by
  have key : ∀ (n : Nat) (b : β) (i : Int) (hs : (i - range.start) % range.step = 0),
      (if range.step > 0 then (range.stop - i + 1).toNat else (i - range.stop + 1).toNat) ≤ n →
      MemReify (IntRange.forIn'.loop range f b i hs) := by
    intro n
    induction n with
    | zero =>
      intro b i hs hn
      rw [IntRange.forIn'.loop.eq_1]
      split
      · rename_i hmem
        exfalso
        simp only [Membership.mem] at hmem
        split at hn <;> simp_all <;> omega
      · exact mr_pure _
    | succ n ih =>
      intro b i hs hn
      rw [IntRange.forIn'.loop.eq_1]
      split
      · rename_i hmem
        refine mr_bind _ _ (hmr _ _ _) (fun r => ?_)
        cases r with
        | done b' => exact mr_pure _
        | yield b' =>
          apply ih
          have := range.step_pos
          simp only [Membership.mem] at hmem
          split at hn <;> split <;> simp_all <;> omega
      · exact mr_pure _
  intro b i hs
  exact key _ b i hs (Nat.le_refl _)

/-- `orig_bind` with a postcondition `Q` on the return value `a` of `p`. -/
theorem orig_bind_post {A B C : OPred} {α β : Type} (p : M α) (f : α → M β) (Q : α → Prop)
    (hp : Orig A B p)
    (hpost : ∀ s m u, A s m u → Side armCls u.mem m (newEvents u (p u)) →
      ∀ a t, p u = .ok a t → Q a)
    (hmr : ∀ a, MemReify (f a))
    (hf : ∀ a, Q a → Orig B C (f a)) :
    Orig A C (p >>= f) := by
  refine ⟨mr_bind p f hp.1 hmr, fun s m u hu hside => ?_⟩
  obtain ⟨dp, hep, hmp⟩ := hp.1 u
  have hnp : newEvents u (p u) = dp := newEvents_of hep
  cases hpu : p u with
  | error e t =>
    rw [bind_err hpu] at hside ⊢
    have h1 := hp.2 s m u hu (by rw [hpu]; exact hside)
    rw [hpu] at h1
    exact ⟨h1.1, (fun _ _ h => by cases h), h1.2.2⟩
  | ok a t =>
    rw [bind_ok hpu] at hside ⊢
    rw [hpu] at hep hmp; dsimp only [finSt] at hep hmp
    obtain ⟨df, hef, hmf⟩ := hmr a t
    have htot : (finSt (f a t)).events.toList = u.events.toList ++ (dp ++ df) := by
      rw [hef, hep, List.append_assoc]
    have hntot : newEvents u (f a t) = dp ++ df := newEvents_of htot
    have hnf : newEvents t (f a t) = df := newEvents_of hef
    rw [hntot, side_append] at hside
    have hside_p : Side armCls u.mem m (newEvents u (p u)) := by rw [hnp]; exact hside.1
    have h1 := hp.2 s m u hu hside_p
    have hqa : Q a := hpost s m u hu hside_p a t hpu
    have hB : B s (replayWrites dp m) t := by rw [← hnp]; exact h1.2.1 a t hpu
    have hside_f : Side armCls t.mem (replayWrites dp m) (newEvents t (f a t)) := by
      rw [hnf, hmp]; exact hside.2
    have h2 := (hf a hqa).2 s (replayWrites dp m) t hB hside_f
    refine ⟨⟨?_, ?_⟩, ?_, fun hid => h2.2.2 (by have := h1.2.2 hid; rw [hpu] at this; exact this)⟩
    · rw [hntot]; exact clsTouchesEl0_append (by rw [← hnp]; exact h1.1.1) (by rw [← hnf]; exact h2.1.1)
    · rw [hntot]; exact ttwWritesInWalk_append (by rw [← hnp]; exact h1.1.2) (by rw [← hnf]; exact h2.1.2)
    · intro b v hv
      rw [hntot, replayWrites_append, ← hnf]
      exact h2.2.1 b v hv

/-- `IntRange.forIn'.loop` with a state-dependent invariant `Inv i b` (for byte-by-byte
`PhysMemRead`/`PhysMemWrite` loops). -/
theorem orig_intLoop_inv {A : OPred} {β : Type} (hRS : ORS A A) (Inv : Int → β → Prop)
    (range : IntRange) (f : (i : Int) → i ∈ range → β → M (ForInStep β))
    (hmr : ∀ i h b, MemReify (f i h b))
    (hf : ∀ i (h : i ∈ range) b, Inv i b →
      Orig A A (f i h b) ∧
      ∀ s m u, A s m u → Side armCls u.mem m (newEvents u (f i h b u)) →
        ∀ r t, f i h b u = .ok r t →
          match r with
          | .yield b' => Inv (i + range.step) b'
          | .done _ => True) :
    ∀ (b : β) (i : Int) (hs : (i - range.start) % range.step = 0),
      Inv i b → Orig A A (IntRange.forIn'.loop range f b i hs) := by
  have key : ∀ (n : Nat) (b : β) (i : Int) (hs : (i - range.start) % range.step = 0),
      (if range.step > 0 then (range.stop - i + 1).toNat else (i - range.stop + 1).toNat) ≤ n →
      Inv i b → Orig A A (IntRange.forIn'.loop range f b i hs) := by
    intro n
    induction n with
    | zero =>
      intro b i hs hn _
      rw [IntRange.forIn'.loop.eq_1]
      split
      · rename_i hmem
        exfalso
        simp only [Membership.mem] at hmem
        split at hn <;> simp_all <;> omega
      · exact orig_pure _ hRS
    | succ n ih =>
      intro b i hs hn hinv
      rw [IntRange.forIn'.loop.eq_1]
      split
      · rename_i hmem
        have ⟨hforig, hfpost⟩ := hf i hmem b hinv
        refine orig_bind_post (f i hmem b) _
          (fun r => match r with | .yield b' => Inv (i + range.step) b' | .done _ => True)
          hforig hfpost
          (fun r => by cases r with
            | done _ => exact mr_pure _
            | yield b' => exact mr_intLoop range f hmr b' _ _)
          (fun r hr => ?_)
        cases r with
        | done b' => exact orig_pure _ hRS
        | yield b' =>
          apply ih
          · have := range.step_pos
            simp only [Membership.mem] at hmem
            split at hn <;> split <;> simp_all <;> omega
          · exact hr
      · exact orig_pure _ hRS
  intro b i hs hinv
  exact key _ b i hs (Nat.le_refl _) hinv


/-! ## Shared dead-feature combinators (`HaveMTE2Ext`, `HaveTME`) -/

theorem orig_haveMTE2_and_bind {A B : OPred} {β : Type} (flag : Bool) (f : Bool → M β)
    (hA : OImp A OEL0)
    (hmr : ∀ b, MemReify (f b))
    (hf : Orig A B (f false)) :
    Orig A B ((do pure ((← HaveMTE2Ext ()) && flag)) >>= f) := by
  have hmr1 : MemReify (do pure ((← HaveMTE2Ext ()) && flag) : M Bool) := by
    unfold HaveMTE2Ext IsFeatureImplemented
    exact mr_bind _ _ (mr_bind _ _ (mr_readReg _) (fun _ => mr_pure _)) (fun _ => mr_pure _)
  refine ⟨mr_bind _ _ hmr1 hmr, fun s m u hu hside => ?_⟩
  have ho := hA s m u hu
  have hfeq : (GetElem?.getElem! (Register.FeatureImpl.get u.regs)
      (Sail.Int.toNatChecked (num_of_Feature .FEAT_MTE2))) = false := by
    have h1 := ho.1.noMTE2
    unfold featureAt at h1
    change u.regs.FeatureImpl[Sail.Int.toNatChecked (num_of_Feature .FEAT_MTE2)]! = false
    rw [← ho.2.2.1.feat]; exact h1
  have he : ((do pure ((← HaveMTE2Ext ()) && flag)) >>= f) u = f false u := by
    unfold HaveMTE2Ext IsFeatureImplemented
    change f ((GetElem?.getElem! (Register.FeatureImpl.get u.regs)
      (Sail.Int.toNatChecked (num_of_Feature .FEAT_MTE2))) && flag) u = f false u
    rw [hfeq]; rfl
  rw [he] at hside ⊢
  exact hf.2 s m u hu hside

theorem orig_haveTME_bind {A B : OPred} {β : Type} (f : Bool → M β)
    (hA : OImp A OEL0)
    (hmr : ∀ b, MemReify (f b))
    (hf : Orig A B (f false)) :
    Orig A B (HaveTME () >>= f) := by
  have hmr1 : MemReify (HaveTME ()) := by
    unfold HaveTME IsFeatureImplemented
    exact mr_bind _ _ (mr_readReg _) (fun _ => mr_pure _)
  refine ⟨mr_bind _ _ hmr1 hmr, fun s m u hu hside => ?_⟩
  have ho := hA s m u hu
  have hfeq : (GetElem?.getElem! (Register.FeatureImpl.get u.regs)
      (Sail.Int.toNatChecked (num_of_Feature .FEAT_TME))) = false := by
    have h1 := ho.1.noTME
    unfold featureAt at h1
    change u.regs.FeatureImpl[Sail.Int.toNatChecked (num_of_Feature .FEAT_TME)]! = false
    rw [← ho.2.2.1.feat]; exact h1
  have he : (HaveTME () >>= f) u = f false u := by
    unfold HaveTME IsFeatureImplemented
    change f (GetElem?.getElem! (Register.FeatureImpl.get u.regs)
      (Sail.Int.toNatChecked (num_of_Feature .FEAT_TME))) u = f false u
    rw [hfeq]
  rw [he] at hside ⊢
  exact hf.2 s m u hu hside

/-! ## `AArch64_MemSingle_read__1` -/

/-- Callee `Orig`/`MemReify` hypotheses for `AArch64_MemSingle_read__1` (supplied by `Origins/Gen`
in the cone). -/
structure MemSingleReadDeps : Prop where
  origUndefBV : ∀ l n, Orig OEL0 OEL0 (undefined_bitvector_at l n)
  origUndefBool : ∀ l, Orig OEL0 OEL0 (undefined_bool_at l ())
  origUndefStatus : ∀ l, Orig OEL0 OEL0 (undefined_PhysMemRetStatus l ())
  origHaveLSE2 : Orig OEL0 OEL0 (HaveLSE2Ext ())
  origAbort : ∀ va f, Orig OTT OFF (AArch64_Abort va f)
  origAlignFault : ∀ acc, Orig OEL0 OEL0 (AlignmentFault acc)
  origCU : ∀ u, Orig OEL0 OEL0 (ConstrainUnpredictableBool u)
  origImpdef : ∀ s, Orig OEL0 OEL0 (__IMPDEF_boolean s)
  origExtRead : ∀ st d sz acc, Orig OEL0 OEL0 (HandleExternalReadAbort st d sz acc)
  mrTagChecked : ∀ va acc, MemReify (AArch64_AccessIsTagChecked va acc)
  mrFailTx : ∀ f b, MemReify (FailTransaction f b)
  mrCheckTag : ∀ d acc pt, MemReify (AArch64_CheckTag d acc pt)
  mrTagFault : ∀ va acc, MemReify (AArch64_TagCheckFault va acc)
  mrSpeLS : ∀ l acc d, MemReify (SPESampleLoadStore l acc d)
  mrMemHasTx : ∀ ma, MemReify (MemHasTransactionalAccess ma)

theorem mr_ite {α : Type} (c : Prop) [Decidable c] (p q : M α)
    (hp : MemReify p) (hq : MemReify q) : MemReify (if c then p else q) := by
  by_cases hc : c
  · rw [ite_eq_left hc]; exact hp
  · rw [ite_eq_right hc]; exact hq

theorem mr_map {α β : Type} (f : α → β) (p : M α) (hp : MemReify p) :
    MemReify (f <$> p) :=
  mr_bind p (fun a => pure (f a)) hp (fun _ => mr_pure _)

theorem mr_assert_bool (c : Bool) (msg : String) :
    MemReify (ArmFull.assert c msg : M Unit) := by
  cases c
  · exact mr_throw (.Assertion msg)
  · exact mr_pure ()

theorem mr_haveTME : MemReify (HaveTME ()) := by
  unfold HaveTME IsFeatureImplemented
  exact mr_bind _ _ (mr_readReg _) (fun _ => mr_pure _)

theorem mr_haveMTE2 : MemReify (HaveMTE2Ext ()) := by
  unfold HaveMTE2Ext IsFeatureImplemented
  exact mr_bind _ _ (mr_readReg _) (fun _ => mr_pure _)

theorem mr_allInAligned (va : BitVec 64) (sz al : Int) :
    MemReify (AllInAlignedQuantity va sz al) := by
  unfold AllInAlignedQuantity
  exact mr_bind _ _ (mr_assert_bool _ _) (fun _ => mr_pure _)

theorem mr_forInInt {β : Type} (r : IntRange) (b : β)
    (f : Int → β → M (ForInStep β)) (hf : ∀ i b, MemReify (f i b)) :
    MemReify (forIn r b f) := by
  show MemReify (IntRange.forIn' r b (fun a _ c => f a c))
  unfold IntRange.forIn'
  exact mr_intLoop _ _ (fun i _ c => hf i c) _ _ _



private theorem bind_assoc_orig {A B : OPred} {α β γ : Type}
    (p : M α) (f : α → M β) (g : β → M γ)
    (h : Orig A B (p >>= fun a => f a >>= g)) :
    Orig A B ((p >>= f) >>= g) := by
  have he : ((p >>= f) >>= g) = (p >>= fun a => f a >>= g) := by
    funext s; simp only [Bind.bind, EStateM.bind]; cases p s <;> rfl
  rw [he]; exact h

private theorem bind_pure_orig {A B : OPred} {α β : Type} (a : α) (f : α → M β)
    (h : Orig A B (f a)) : Orig A B ((pure a : M α) >>= f) := h

section MrAuto
open Lean Meta Elab Tactic

meta partial def solveMR (goal : MVarId) : MetaM Unit := goal.withContext do
  let ty ← instantiateMVars (← goal.getType)
  let ty ← whnfR ty
  unless ty.isAppOfArity ``MemReify 2 do
    throwError "mr_auto: expected MemReify, got {ty}"
  let p := (ty.getArg! 1).consumeMData
  if let .letE n vty v b _ := p then
    let pf ← withLetDecl n vty v fun x => do
      let g ← mkFreshExprMVar (mkApp2 (mkConst ``MemReify) (ty.getArg! 0) (b.instantiate1 x))
      solveMR g.mvarId!
      mkLetFVars #[x] (← instantiateMVars g)
    goal.assign pf
    return
  let p ← whnfCore p
  let fn := p.getAppFn
  let some nm := fn.constName? | throwError "mr_auto: non-const head {p}"
  if nm == ``Bind.bind || nm == ``EStateM.bind then
    let gs ← goal.apply (mkConst ``mr_bind)
    solveMR gs[0]!
    let (_, g1) ← gs[1]!.intro1
    solveMR g1
    return
  if nm == ``ite then
    let gs ← goal.apply (mkConst ``mr_ite)
    solveMR gs[0]!
    solveMR gs[1]!
    return
  if nm == ``Functor.map || nm == ``EStateM.map then
    let gs ← goal.apply (mkConst ``mr_map)
    solveMR gs[0]!
    return
  if nm == ``ForIn.forIn then
    let gs ← goal.apply (mkConst ``mr_forInInt)
    let (_, g1) ← gs[0]!.intro1
    let (_, g2) ← g1.intro1
    solveMR g2
    return
  if nm == ``Pure.pure || nm == ``EStateM.pure then
    let _ ← goal.apply (mkConst ``mr_pure); return
  if nm == ``EStateM.throw then
    let _ ← goal.apply (mkConst ``mr_throw); return
  if nm == ``ArmFull.readReg || nm == ``Sail.ConcurrencyInterfaceV1.PreSail.readReg then
    let _ ← goal.apply (mkConst ``mr_readReg); return
  if nm == ``ArmFull.occLabel || nm == ``Sail.ConcurrencyInterfaceV1.PreSail.occLabel then
    let _ ← goal.apply (mkConst ``mr_occ); return
  if nm == ``ArmFull.assert || nm == ``Sail.ConcurrencyInterfaceV1.PreSail.assert then
    let _ ← goal.apply (mkConst ``mr_assert_bool); return
  if nm == ``ArmFull.Functions.HaveTME then
    let _ ← goal.apply (mkConst ``mr_haveTME); return
  if nm == ``ArmFull.Functions.HaveMTE2Ext then
    let _ ← goal.apply (mkConst ``mr_haveMTE2); return
  if nm == ``ArmFull.Functions.AllInAlignedQuantity then
    let _ ← goal.apply (mkConst ``mr_allInAligned); return
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    if decl.userName.toString.startsWith "hmr_" then
      let (_, _, concl) ← forallMetaTelescope (← instantiateMVars decl.type)
      if concl.isAppOfArity ``MemReify 2 && concl.appArg!.getAppFn.constName? == some nm then
        let gs ← goal.apply decl.toExpr
        if gs.isEmpty then return
  throwError "mr_auto: stuck on head {nm}"

elab "mr_auto" : tactic => do
  let g ← getMainGoal
  solveMR g
end MrAuto

/-- Proves `Orig OEL0 OEL0 (AArch64_MemSingle_read__1 ...)` for in-scope EL0 data accesses. -/
theorem orig_memSingle_read (hTE : SupplyTranslateEquiv) (deps : MemSingleReadDeps)
    (address : BitVec 64) (size : Nat) (accdesc_in : AccessDescriptor)
    (aligned ispair : Bool)
    (hacc : AccInScopeV2 accdesc_in)
    (hdata : accdesc_in.acctype ≠ .AccessType_IFETCH)
    (hrw : accdesc_in.read = true ∨ accdesc_in.write = true) :
    Orig OEL0 OEL0 (AArch64_MemSingle_read__1 address size accdesc_in aligned ispair) := by
  have hmr_phys : ∀ d sz a, MemReify (PhysMemRead d sz a none) := fun d sz a =>
    (SSDirect.ArmFull.Functions.PhysMemRead d sz a none).1
  have hmr_tr : ∀ va a al sz, MemReify (AArch64_TranslateAddress va a al sz) := fun va a al sz =>
    (translateAddress_sideSync va a al sz).1
  have hmr_ubv : ∀ l n, MemReify (undefined_bitvector_at l n) := fun l n => (deps.origUndefBV l n).1
  have hmr_ub : ∀ l u, MemReify (undefined_bool_at l u) := fun l _ => (deps.origUndefBool l).1
  have hmr_us : ∀ l u, MemReify (undefined_PhysMemRetStatus l u) := fun l _ => (deps.origUndefStatus l).1
  have hmr_lse2 : ∀ u, MemReify (HaveLSE2Ext u) := fun _ => deps.origHaveLSE2.1
  have hmr_ab : ∀ va f, MemReify (AArch64_Abort va f) := fun va f => (deps.origAbort va f).1
  have hmr_af : ∀ a, MemReify (AlignmentFault a) := fun a => (deps.origAlignFault a).1
  have hmr_cu : ∀ u, MemReify (ConstrainUnpredictableBool u) := fun u => (deps.origCU u).1
  have hmr_imp : ∀ s, MemReify (__IMPDEF_boolean s) := fun s => (deps.origImpdef s).1
  have hmr_er : ∀ st d sz a, MemReify (HandleExternalReadAbort st d sz a) := fun st d sz a => (deps.origExtRead st d sz a).1
  have hmr_tc := deps.mrTagChecked
  have hmr_ft := deps.mrFailTx
  have hmr_ct := deps.mrCheckTag
  have hmr_tf := deps.mrTagFault
  have hmr_sp := deps.mrSpeLS
  have hmr_tx := deps.mrMemHasTx
  -- Step-by-step closure of `AArch64_MemSingle_read__1`
  unfold AArch64_MemSingle_read__1
  refine orig_assert_bind _ _ _ ?_ (fun hsz_b => ?_); · mr_auto
  have hsz := size_cases_of_assert size hsz_b
  refine orig_bind OEL0 _ _ (mapG origClosedE _ _ (orig_bind OEL0 _ _ (orig_occ _ ors_EE) (fun l => deps.origUndefBV l _))) (fun vn => ?_)
  refine orig_bind OEL0 _ _ deps.origHaveLSE2 (fun w0 => ?_)
  -- Factor the post-alignment continuation once we have `hpage : address.toNat % 4096 + size ≤ 4096`
  suffices hpost : address.toNat % 4096 + size ≤ 4096 → _ by
    refine orig_ite _ _ _ (fun _ => ?_) (fun _ => ?_)
    · refine bind_assoc_orig _ _ _ ?_
      unfold AllInAlignedQuantity
      refine bind_assoc_orig _ _ _ ?_
      refine orig_assert_bind _ _ _ ?_ (fun _ => ?_); · mr_auto
      refine bind_pure_orig _ _ ?_
      refine orig_assert_bind _ _ _ ?_ (fun hal => hpost (page_bound_of_allInAligned16 address size hsz hal)); mr_auto
    · refine orig_assert_bind _ _ _ ?_ (fun hal => hpost (page_bound_of_isAligned address size hsz hal)); mr_auto
  intro hpage
  -- HaveMTE2Ext = false -> accdesc = accdesc_in
  refine orig_haveMTE2_and_bind accdesc_in.tagchecked _ (oimp_refl OEL0) ?_ ?_; · intro _; mr_auto
  simp only [Bool.false_eq_true, ite_false]
  refine bind_pure_orig _ _ ?_
  -- AArch64_TranslateAddress
  refine orig_translateAddress_bind hTE address accdesc_in aligned size hacc _ ?_ ?_; · intro _; mr_auto
  intro hs memaddrdesc hpf
  -- Case on IsFault memaddrdesc
  by_cases hflt : IsFault memaddrdesc = true
  · rw [ite_eq_left hflt]
    exact orig_bind OFF _ _ (oel0At_of_oel0_off (deps.origAbort _ _)) (fun _ =>
      ⟨by mr_auto, fun _ _ _ h => h.elim⟩)
  · have hnf : IsFault memaddrdesc = false := Bool.eq_false_iff.mpr hflt
    rw [ite_eq_right hflt]
    obtain ⟨hpa_mod, hpage_ok⟩ := hpf hnf
    have hpa_lt : memaddrdesc.paddress.address.toNat + size ≤ 2 ^ 56 := by
      have := memaddrdesc.paddress.address.isLt
      omega
    have hbytes : ∀ a, memaddrdesc.paddress.address.toNat ≤ a →
        a < memaddrdesc.paddress.address.toNat + size → IsEl0ReadByte hs a := by
      intro a hlo hhi
      have hi : address.toNat % 4096 + (a - memaddrdesc.paddress.address.toNat) < 4096 := by omega
      have h1 := (hpage_ok hdata hrw (a - memaddrdesc.paddress.address.toNat) hi).1
      rwa [Nat.add_sub_cancel' hlo] at h1
    -- HaveTME = false
    refine orig_haveTME_bind _ oel0At_to_oel0 ?_ ?_; · intro _; mr_auto
    simp only [Bool.false_eq_true, ite_false]
    -- HaveMTE2Ext = false
    refine orig_haveMTE2_and_bind accdesc_in.tagchecked _ oel0At_to_oel0 ?_ ?_; · intro _; mr_auto
    simp only [Bool.false_eq_true, ite_false]
    -- SPESampleInFlight = false
    refine orig_readIdle_bind _ (fun _ _ _ h => oel0_idle h.2) ?_ ?_; · intro _; mr_auto
    simp only [Bool.false_eq_true, ite_false]
    -- atomic + memstatus
    refine orig_bind (OEL0At hs) _ _ (orig_bind (OEL0At hs) _ _ (orig_occ _ (ors_at hs)) (fun l => oel0At_of_oel0 (deps.origUndefBool l))) (fun atomic0 => ?_)
    refine orig_bind (OEL0At hs) _ _ (orig_ite _ _ _ (fun _ => orig_pure _ (ors_at hs)) (fun _ =>
      orig_ite _ _ _ (fun _ =>
        orig_bind (OEL0At hs) _ _ (orig_ite _ _ _ (fun _ => orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origCU _)) (fun _ => orig_pure _ (ors_at hs))) (fun _ => orig_pure _ (ors_at hs))) (fun _ =>
        orig_ite _ _ _ (fun _ => orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origAlignFault _)) (fun _ => orig_bind OFF _ _ (oel0At_of_oel0_off (deps.origAbort _ _)) (fun _ => orig_pure _ (fun _ _ _ _ h _ => h.elim)))) (fun _ => orig_pure _ (ors_at hs))))
      (fun _ => orig_ite _ _ _ (fun _ => orig_pure _ (ors_at hs)) (fun _ => oel0At_of_oel0 (deps.origImpdef _))))) (fun atomic => ?_)
    refine orig_bind (OEL0At hs) _ _ (orig_bind (OEL0At hs) _ _ (orig_occ _ (ors_at hs)) (fun l => oel0At_of_oel0 (deps.origUndefStatus l))) (fun memstatus0 => ?_)
    -- Now the 3 PhysMemRead branches!
    refine orig_weaken _ ?_ (oimp_refl (OEL0At hs)) (oel0At_to_oel0 (hs := hs))
    refine orig_ite _ _ _ (fun _ => ?_) (fun _ => ?_)
    · -- Branch 1: single atomic PhysMemRead of `size` bytes
      refine orig_bind (OEL0At hs) _ _ (mapG (origClosedAt hs) _ _ (orig_physMemRead_at memaddrdesc size accdesc_in none hs hbytes)) (fun w16 => ?_)
      refine orig_ite _ _ _ (fun _ => orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origExtRead _ _ _ _)) (fun _ => orig_pure _ (ors_at hs))) (fun _ => orig_pure _ (ors_at hs))
    · refine orig_ite _ _ _ (fun _ => ?_) (fun _ => ?_)
      · -- Branch 2: aligned pair (two halfsize PhysMemReads)
        refine orig_assert_bind _ _ _ ?_ (fun hsz816 => ?_); · mr_auto
        have hhalf : Sail.Int.toNatChecked (Int.ediv size 2) = size / 2 := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hsz816
          rcases hsz816 with rfl | rfl <;> decide
        have hhalf_pos : size = 8 ∨ size = 16 := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hsz816; exact hsz816
        refine orig_bind (OEL0At hs) _ _ (mapG (origClosedAt hs) _ _ (orig_bind (OEL0At hs) _ _ (orig_occ _ (ors_at hs)) (fun l => oel0At_of_oel0 (deps.origUndefBV l _)))) (fun _ => ?_)
        refine orig_bind (OEL0At hs) _ _ (mapG (origClosedAt hs) _ _ (orig_bind (OEL0At hs) _ _ (orig_occ _ (ors_at hs)) (fun l => oel0At_of_oel0 (deps.origUndefBV l _)))) (fun _ => ?_)
        refine orig_bind (OEL0At hs) _ _ (mapG (origClosedAt hs) _ _ (orig_physMemRead_at memaddrdesc _ accdesc_in none hs (fun a hlo hhi => hbytes a hlo (by omega)))) (fun _ => ?_)
        refine orig_ite _ _ _ (fun _ => orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origExtRead _ _ _ _)) (fun _ => ?_)) (fun _ => ?_)
        all_goals
          refine orig_bind (OEL0At hs) _ _ (mapG (origClosedAt hs) _ _ (orig_physMemRead_at _ _ accdesc_in none hs (fun a hlo hhi => ?_))) (fun _ => ?_)
          · dsimp only at hlo hhi
            rw [show (BitVec.addInt memaddrdesc.paddress.address (Sail.Int.toNatChecked (Int.ediv size 2) : Int)).toNat = memaddrdesc.paddress.address.toNat + size / 2 by rw [hhalf]; exact addInt_toNat_eq memaddrdesc.paddress.address (size / 2) (by omega)] at hlo hhi
            exact hbytes a (by omega) (by omega)
          · refine orig_ite _ _ _ (fun _ => orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origExtRead _ _ _ _)) (fun _ => orig_pure _ (ors_at hs))) (fun _ => orig_pure _ (ors_at hs))
      · -- Branch 3: byte-by-byte loop `for i in [0 : size - 1 : 1]i`
        refine orig_bind (OEL0At hs) _ _ ?_ (fun _ => orig_pure _ (ors_at hs))
        refine orig_bind (OEL0At hs) _ _ ?_ (fun _ => orig_pure _ (ors_at hs))
        show Orig (OEL0At hs) (OEL0At hs) (IntRange.forIn' _ _ _)
        unfold IntRange.forIn'
        have hup : Sail.Int.toNatChecked ((size : Int) -i 1) = size - 1 := by
          rcases hsz with rfl | rfl | rfl | rfl | rfl <;> decide
        refine orig_intLoop_inv (ors_at hs)
          (fun i lv => 0 ≤ i ∧ i ≤ size ∧ (i < size → lv.1.paddress.address.toNat = memaddrdesc.paddress.address.toNat + i.toNat))
          _ _ ?_ (fun i hi lv hinv => ?_) _ _ _ ⟨by dsimp; omega, by dsimp; omega, fun _ => by simp⟩
        · intro _ _ _; mr_auto
        obtain ⟨hi0, hisz, hpa_cur⟩ := hinv
        have hi_lt : i.toNat < size := by
          simp only [Membership.mem] at hi
          have hhi := hi.1.2
          rw [hup] at hhi
          omega
        have hpa_cur1 : lv.1.paddress.address.toNat = memaddrdesc.paddress.address.toNat + i.toNat := hpa_cur (by omega)
        have hbyte_i : ∀ a, lv.1.paddress.address.toNat ≤ a → a < lv.1.paddress.address.toNat + 1 → IsEl0ReadByte hs a := by
          intro a hlo hhi
          exact hbytes a (by omega) (by omega)
        have hstep_orig : Orig (OEL0At hs) (OEL0At hs) (do
            let w__19 ← PhysMemRead lv.1 1 accdesc_in none
            if (IsFault__2 w__19.1 : Bool) then HandleExternalReadAbort w__19.1 lv.1 1 accdesc_in else pure ()
            pure (ForInStep.yield ({ lv.1 with paddress := { lv.1.paddress with address := BitVec.addInt lv.1.paddress.address 1 } },
              w__19.1, Sail.BitVec.updateSubrange lv.2.2 (Sail.Int.toNatChecked ((8 *i i) +i 7))
                (Sail.Int.toNatChecked (8 *i i)) (Sail.BitVec.castWidth w__19.2)))) := by
          refine orig_bind (OEL0At hs) _ _ (orig_physMemRead_at lv.1 1 accdesc_in none hs hbyte_i) (fun w19 => ?_)
          refine orig_ite _ _ _ (fun _ => orig_bind (OEL0At hs) _ _ (oel0At_of_oel0 (deps.origExtRead _ _ _ _)) (fun _ => orig_pure _ (ors_at hs))) (fun _ => orig_pure _ (ors_at hs))
        refine ⟨hstep_orig, fun _ _ _ _ _ r t hr => ?_⟩
        -- Extract that `r` is `.yield` with `paddress.address = BitVec.addInt lv.1.paddress.address 1`
        dsimp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure] at hr
        cases hp1 : PhysMemRead lv.1 1 accdesc_in none _ with
        | error _ _ => rw [hp1] at hr; cases hr
        | ok w19 t1 =>
          rw [hp1] at hr; dsimp only at hr
          by_cases hf2 : IsFault__2 w19.1 = true
          · rw [ite_eq_left hf2] at hr; dsimp only [EStateM.bind] at hr
            cases hp2 : HandleExternalReadAbort w19.1 lv.1 1 accdesc_in t1 with
            | error _ _ => rw [hp2] at hr; cases hr
            | ok _ t2 =>
              rw [hp2] at hr; dsimp only [EStateM.bind, EStateM.pure] at hr
              simp only [EStateM.Result.ok.injEq] at hr
              rcases hr with ⟨rfl, _⟩
              dsimp only
              refine ⟨by omega, by omega, fun hi_next => ?_⟩
              rw [addInt1_toNat_eq lv.1.paddress.address (by omega), hpa_cur1]
              omega
          · rw [ite_eq_right hf2] at hr; dsimp only [EStateM.bind, EStateM.pure] at hr
            simp only [EStateM.Result.ok.injEq] at hr
            rcases hr with ⟨rfl, _⟩
            dsimp only
            refine ⟨by omega, by omega, fun hi_next => ?_⟩
            rw [addInt1_toNat_eq lv.1.paddress.address (by omega), hpa_cur1]
            omega

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
