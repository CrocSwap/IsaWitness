/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.GenRules
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.SupplyPred

@[expose] public noncomputable section
/-!
# D2758: the `OrigS OEL0S` rules of `Origins/Gen.lean`

The generator proves `OrigS OEL0S A B` (`OrigS.lean`, `SupplyPred.lean`): the entry predicate is
`OEL0S = OriginsSupply ∧ OEL0`. Each rule here is the `OrigS` twin of a `GenRules.lean` rule:

* its `Orig` half is the `GenRules` rule, moved between `OEL0S` and `OEL0` under the supply
  (`orig_oel0_of_S`, `orig_S_of_oel0`; the post `B` is unchanged);
* its `OSee` half: the first step raises no SEE error and keeps the state (a register read,
  `osee_read_bind`), or it is a step with its own `OrigS` (`origS_bind_post`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.Thread
open IsaWitness.ModelIface.Arch.Interface.OriginsSupply

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
set_option autoImplicit false

/-! ## Moving `Orig` between `OEL0S` and `OEL0` -/

theorem orig_oel0_of_S {B : OPred} {α : Type} {q : M α} (hSup : OriginsSupply)
    (h : Orig OEL0S B q) : Orig OEL0 B q :=
  ⟨h.1, fun s m u hu hs => h.2 s m u ⟨hSup, hu⟩ hs⟩

theorem orig_S_of_oel0 {B : OPred} {α : Type} {q : M α} (hmr : MemReify q)
    (h : OriginsSupply → Orig OEL0 B q) : Orig OEL0S B q :=
  ⟨hmr, fun s m u hu hs => (h hu.1).2 s m u hu.2 hs⟩

theorem ows_S_of {B : OPred} {α : Type} {r : RegisterRef ArmFull.Regs α} {v : α}
    (h : OWS OEL0 B r v) : OWS OEL0S B r v :=
  ⟨fun s m u hu => h.1 s m u hu.2, h.2⟩

/-- `OWS OEL0 OEL0` gives `OWS OEL0S OEL0S` (the supply is a constant). -/
theorem ows_SS_of {α : Type} {r : RegisterRef ArmFull.Regs α} {v : α}
    (h : OWS OEL0 OEL0 r v) : OWS OEL0S OEL0S r v :=
  ⟨fun s m u hu => ⟨hu.1, h.1 s m u hu.2⟩, h.2⟩

theorem ors_ST : ORS OEL0S OTT := fun s m u t h hr => ors_ET s m u t h.2 hr

/-! ## `OSee` of a register read followed by `k` -/

/-- `p` returns `g u` and keeps the state: `OSee` of `p >>= k` from `OSee` of `k` at the values
`Q` that `p` returns from `A`. -/
theorem osee_read_bind {E A : OPred} {α β : Type} (p : M α) (g : St → α)
    (hp : ∀ u, p u = .ok (g u) u) (k : α → M β) (Q : α → Prop)
    (hQ : ∀ s m u, A s m u → Q (g u)) (hk : ∀ a, Q a → OSee E A (k a)) :
    OSee E A (p >>= k) := by
  intro s m u hu hside e t he hse
  have h1 : (p >>= k) u = k (g u) u := bind_ok (hp u)
  rw [h1] at hside he ⊢
  exact hk (g u) (hQ s m u hu) s m u hu hside e t he hse

/-! ## Writes, events, control flow -/

theorem origS_writeReg_ows {E A B : OPred} {α : Type} (r : RegisterRef ArmFull.Regs α) (v : α)
    (h : OWS A B r v) : OrigS E A B (writeReg r v : M PUnit) :=
  origS_of_nosee (orig_writeReg_ows r v h) (nosee_of_ok fun _ => ⟨_, _, rfl⟩)

theorem origS_log {E A B : OPred} (e : Sail.ConcurrencyInterfaceV1.Event)
    (hnm : nonMemEventB e = true) (hr : ORS A B) :
    OrigS E A B (PreSail.logEvent e : M Unit) :=
  origS_of_nosee (orig_log e hnm hr) (nosee_of_ok fun _ => ⟨_, _, rfl⟩)

theorem origS_false {E A B : OPred} {α : Type} (p : M α) (_hmr : MemReify p) (h : False) :
    OrigS E A B p :=
  h.elim

theorem origS_bind_noret {E A C : OPred} {α β : Type} (p : M α) (f : α → M β)
    (hp : OrigS E A OFF p) (hmrf : ∀ a, MemReify (f a)) : OrigS E A C (p >>= f) :=
  origS_bind OFF p f hp (fun a => ⟨⟨hmrf a, fun _ _ _ h => h.elim⟩, fun _ _ _ h => h.elim⟩)

theorem origS_ite_gen {E A B : OPred} {α : Type} (c : Prop) [Decidable c] (p q : M α)
    (hp : c → OrigS E A B p) (hq : ¬ c → OrigS E A B q) : OrigS E A B (if c then p else q) := by
  by_cases hc : c
  · rw [ite_eq_left hc]; exact hp hc
  · rw [ite_eq_right hc]; exact hq hc

theorem origS_iteE {E A B : OPred} {ε α : Type} (c : Prop) [Decidable c] (p q : ExceptT ε M α)
    (hp : c → OrigS E A B p.run) (hq : ¬ c → OrigS E A B q.run) :
    OrigS E A B (if c then p else q).run := by
  by_cases hc : c
  · rw [ite_eq_left hc]; exact hp hc
  · rw [ite_eq_right hc]; exact hq hc

theorem origS_assert_bind_gen {E A B : OPred} {β : Type} (c : Bool) (msg : String)
    (f : Unit → M β) (hf : c = true → OrigS E A B (f ())) :
    OrigS E A B ((ArmFull.assert c msg : M Unit) >>= f) := by
  cases c with
  | false =>
    have e : ((ArmFull.assert false msg : M Unit) >>= f) = EStateM.throw (.Assertion msg) := by
      funext u; rfl
    rw [e]; exact origS_throw _ (othrowOK_N _ _ _ rfl)
  | true =>
    have e : ((ArmFull.assert true msg : M Unit) >>= f) = f () := by funext u; rfl
    rw [e]; exact hf rfl

theorem origS_assert_bindE {E A B : OPred} {ε β : Type} (c : Bool) (msg : String)
    (f : Unit → ExceptT ε M β) (hf : c = true → OrigS E A B (f ()).run) :
    OrigS E A B (((monadLift (ArmFull.assert c msg : M Unit) : ExceptT ε M Unit) >>= f).run) := by
  cases c with
  | false =>
    have e : (((monadLift (ArmFull.assert false msg : M Unit) : ExceptT ε M Unit) >>= f).run) =
        EStateM.throw (.Assertion msg) := by funext u; rfl
    rw [e]; exact origS_throw _ (othrowOK_N _ _ _ rfl)
  | true =>
    have e : (((monadLift (ArmFull.assert true msg : M Unit) : ExceptT ε M Unit) >>= f).run) =
        (f ()).run := by funext u; rfl
    rw [e]; exact hf rfl

/-! ## Register reads with a known value -/

theorem origS_readPSTATE_bind {B : OPred} {β : Type} (k : ProcState → M β)
    (hmr : ∀ w : ProcState, MemReify (k w))
    (hk : ∀ w : ProcState, w.EL = 0#2 → w.nRW = 0#1 → OrigS OEL0S OEL0S B (k w)) :
    OrigS OEL0S OEL0S B ((readReg Register.PSTATE : M ProcState) >>= k) :=
  ⟨orig_S_of_oel0 (mr_bind _ k (mr_readReg Register.PSTATE) hmr) (fun hSup =>
      orig_readPSTATE_bind k hmr (fun w h1 h2 => orig_oel0_of_S hSup (hk w h1 h2).1)),
    osee_read_bind _ (fun u => u.regs.PSTATE) (fun _ => rfl) k
      (fun w => w.EL = 0#2 ∧ w.nRW = 0#1) (fun _ _ _ hu => ⟨oel0_el hu.2, oel0_nrw hu.2⟩)
      (fun w hw => (hk w hw.1 hw.2).2)⟩

theorem origS_readIdle_bind_gen {E A B : OPred} {β : Type} (hA : OImp A OTT) (k : Bool → M β)
    (hmr : ∀ b : Bool, MemReify (k b))
    (hk : ∀ b : Bool, b = false → OrigS E A B (k b)) :
    OrigS E A B ((readReg Register.SPESampleInFlight : M Bool) >>= k) :=
  ⟨orig_readIdle_bind_gen hA k hmr (fun b hb => (hk b hb).1),
    osee_read_bind _ (fun u => Register.SPESampleInFlight.get u.regs) (fun _ => rfl) k
      (fun b => b = false) (fun s m u hu => hA s m u hu) (fun b hb => (hk b hb).2)⟩

/-- A feature flag fixed by `OriginControls`. -/
theorem origS_isFeatureImplemented_bind {B : OPred} {β : Type} (feat : Feature) (b : Bool)
    (hfeat : ∀ s, OriginControls s → featureAt s.regs feat = b)
    (f : Bool → M β) (hmr : ∀ x, MemReify (f x)) (hf : OrigS OEL0S OEL0S B (f b)) :
    OrigS OEL0S OEL0S B (IsFeatureImplemented feat >>= f) := by
  have hmrp : MemReify (IsFeatureImplemented feat : M Bool) := by
    unfold IsFeatureImplemented
    exact mr_bind _ _ (mr_readReg _) (fun _ => mr_pure _)
  refine ⟨orig_S_of_oel0 (mr_bind _ _ hmrp hmr) (fun hSup =>
      orig_isFeatureImplemented_bind feat b hfeat f hmr (orig_oel0_of_S hSup hf.1)),
    osee_read_bind _ (fun u => (GetElem?.getElem! (Register.FeatureImpl.get u.regs)
      (Sail.Int.toNatChecked (num_of_Feature feat)))) (fun _ => rfl) f (fun x => x = b)
      (fun s m u hu => ?_) (fun x hx => by subst hx; exact hf.2)⟩
  have h1 := hfeat s hu.2.1
  unfold featureAt at h1
  change u.regs.FeatureImpl[Sail.Int.toNatChecked (num_of_Feature feat)]! = b
  rw [← hu.2.2.2.1.feat]
  exact h1

theorem origS_featFalse_bind {B : OPred} {β : Type} (f : Feature) (k : Bool → M β)
    (hf : ∀ s, OriginControls s → featureAt s.regs f = false)
    (hmr : ∀ b : Bool, MemReify (k b)) (hk : OrigS OEL0S OEL0S B (k false)) :
    OrigS OEL0S OEL0S B ((IsFeatureImplemented f : M Bool) >>= k) :=
  origS_isFeatureImplemented_bind f false hf k hmr hk

theorem origS_noRme_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : OrigS OEL0S OEL0S B (k false)) :
    OrigS OEL0S OEL0S B ((IsFeatureImplemented .FEAT_RME : M Bool) >>= k) :=
  origS_featFalse_bind .FEAT_RME k (fun _ h => h.noRme) hmr hk

theorem origS_noLS64_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : OrigS OEL0S OEL0S B (k false)) :
    OrigS OEL0S OEL0S B ((IsFeatureImplemented .FEAT_LS64 : M Bool) >>= k) :=
  origS_featFalse_bind .FEAT_LS64 k (fun _ h => h.noLS64) hmr hk

theorem origS_noTHE_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : OrigS OEL0S OEL0S B (k false)) :
    OrigS OEL0S OEL0S B ((IsFeatureImplemented .FEAT_THE : M Bool) >>= k) :=
  origS_featFalse_bind .FEAT_THE k (fun _ h => h.noTHE) hmr hk

theorem origS_noTME_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : OrigS OEL0S OEL0S B (k false)) :
    OrigS OEL0S OEL0S B ((IsFeatureImplemented .FEAT_TME : M Bool) >>= k) :=
  origS_featFalse_bind .FEAT_TME k (fun _ h => h.noTME) hmr hk

theorem origS_noMTE2_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : OrigS OEL0S OEL0S B (k false)) :
    OrigS OEL0S OEL0S B ((IsFeatureImplemented .FEAT_MTE2 : M Bool) >>= k) :=
  origS_featFalse_bind .FEAT_MTE2 k (fun _ h => h.noMTE2) hmr hk

theorem origS_noSME_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : OrigS OEL0S OEL0S B (k false)) :
    OrigS OEL0S OEL0S B ((IsFeatureImplemented .FEAT_SME : M Bool) >>= k) :=
  origS_featFalse_bind .FEAT_SME k (fun _ h => h.noSME) hmr hk

theorem origS_noGCS_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : OrigS OEL0S OEL0S B (k false)) :
    OrigS OEL0S OEL0S B ((IsFeatureImplemented .FEAT_GCS : M Bool) >>= k) :=
  origS_featFalse_bind .FEAT_GCS k (fun _ h => h.noGCS) hmr hk

theorem origS_noSME2_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : OrigS OEL0S OEL0S B (k false)) :
    OrigS OEL0S OEL0S B ((IsFeatureImplemented .FEAT_SME2 : M Bool) >>= k) :=
  origS_featFalse_bind .FEAT_SME2 k (fun _ h => h.noSME2) hmr hk

theorem origS_noMOPS_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : OrigS OEL0S OEL0S B (k false)) :
    OrigS OEL0S OEL0S B ((IsFeatureImplemented .FEAT_MOPS : M Bool) >>= k) :=
  origS_featFalse_bind .FEAT_MOPS k (fun _ h => h.noMOPS) hmr hk

theorem origS_haveTME_bind_gen {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : OrigS OEL0S OEL0S B (k false)) :
    OrigS OEL0S OEL0S B ((HaveTME () : M Bool) >>= k) :=
  origS_noTME_bind k hmr hk

theorem origS_haveMTE2Ext_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : OrigS OEL0S OEL0S B (k false)) :
    OrigS OEL0S OEL0S B ((HaveMTE2Ext () : M Bool) >>= k) :=
  origS_noMTE2_bind k hmr hk

theorem origS_haveSME_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : OrigS OEL0S OEL0S B (k false)) :
    OrigS OEL0S OEL0S B ((HaveSME () : M Bool) >>= k) :=
  origS_noSME_bind k hmr hk

theorem origS_haveSME2_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : OrigS OEL0S OEL0S B (k false)) :
    OrigS OEL0S OEL0S B ((HaveSME2 () : M Bool) >>= k) :=
  origS_noSME2_bind k hmr hk

theorem origS_haveGCS_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : OrigS OEL0S OEL0S B (k false)) :
    OrigS OEL0S OEL0S B ((HaveGCS () : M Bool) >>= k) :=
  origS_noGCS_bind k hmr hk

theorem origS_haveFeatMOPS_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : OrigS OEL0S OEL0S B (k false)) :
    OrigS OEL0S OEL0S B ((HaveFeatMOPS () : M Bool) >>= k) :=
  origS_noMOPS_bind k hmr hk

theorem origS_haveTHExt_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : OrigS OEL0S OEL0S B (k false)) :
    OrigS OEL0S OEL0S B ((HaveTHExt () : M Bool) >>= k) :=
  origS_noTHE_bind k hmr hk

theorem origS_haveFeatLS64_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : OrigS OEL0S OEL0S B (k false)) :
    OrigS OEL0S OEL0S B ((HaveFeatLS64 () : M Bool) >>= k) :=
  origS_noLS64_bind k hmr hk

theorem origS_haveRME_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : OrigS OEL0S OEL0S B (k false)) :
    OrigS OEL0S OEL0S B ((HaveRME () : M Bool) >>= k) :=
  origS_noRme_bind k hmr hk

theorem origS_noLS64_V_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : OrigS OEL0S OEL0S B (k false)) :
    OrigS OEL0S OEL0S B ((IsFeatureImplemented .FEAT_LS64_V : M Bool) >>= k) :=
  origS_featFalse_bind .FEAT_LS64_V k (fun _ h => h.noLS64_V) hmr hk

theorem origS_noLS64_ACCDATA_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : OrigS OEL0S OEL0S B (k false)) :
    OrigS OEL0S OEL0S B ((IsFeatureImplemented .FEAT_LS64_ACCDATA : M Bool) >>= k) :=
  origS_featFalse_bind .FEAT_LS64_ACCDATA k (fun _ h => h.noLS64_ACCDATA) hmr hk

theorem origS_haveFeatLS64_V_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : OrigS OEL0S OEL0S B (k false)) :
    OrigS OEL0S OEL0S B ((HaveFeatLS64_V () : M Bool) >>= k) :=
  origS_noLS64_V_bind k hmr hk

theorem origS_haveFeatLS64_ACCDATA_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : OrigS OEL0S OEL0S B (k false)) :
    OrigS OEL0S OEL0S B ((HaveFeatLS64_ACCDATA () : M Bool) >>= k) :=
  origS_noLS64_ACCDATA_bind k hmr hk

/-! ## Postconditions of a step (`OrigPost`) -/

theorem origS_bind_post_gen {B : OPred} {α β : Type} (p : M α) (f : α → M β) (Q : α → Prop)
    (hpost : OrigPost p Q) (hp : OrigS OEL0S OEL0S OEL0S p)
    (hmrf : ∀ a, MemReify (f a))
    (hf : ∀ a, Q a → OrigS OEL0S OEL0S B (f a)) : OrigS OEL0S OEL0S B (p >>= f) :=
  origS_bind_post OEL0S p f Q (fun s m u a t hu _ h => hpost s m u hu.2 a t h) hp hmrf hf

theorem liftM_bind_run {ε α β : Type} (p : M α) (f : α → ExceptT ε M β) :
    ((liftM p : ExceptT ε M α) >>= f).run = (p >>= fun a => (f a).run) := by
  funext s
  show (ExceptT.bind (ExceptT.lift p) f).run s = _
  simp only [ExceptT.bind, ExceptT.lift, ExceptT.run, ExceptT.mk, ExceptT.bindCont,
    Bind.bind, EStateM.bind, Functor.map, EStateM.map]
  cases p s <;> rfl

theorem origS_bind_postE_gen {B : OPred} {ε α β : Type} (p : M α)
    (f : α → ExceptT ε M β) (Q : α → Prop)
    (hpost : OrigPost p Q) (hp : OrigS OEL0S OEL0S OEL0S p)
    (hmrf : ∀ a, MemReify (f a).run)
    (hf : ∀ a, Q a → OrigS OEL0S OEL0S B (f a).run) :
    OrigS OEL0S OEL0S B ((liftM p : ExceptT ε M α) >>= f).run := by
  rw [liftM_bind_run]
  exact origS_bind_post_gen p (fun a => (f a).run) Q hpost hp hmrf hf

theorem origS_readPSTATE_bindE {B : OPred} {ε β : Type} (f : ArmFull.ProcState → ExceptT ε M β)
    (hmr : ∀ w : ArmFull.ProcState, MemReify (f w).run)
    (hf : ∀ w : ArmFull.ProcState, w.EL = 0#2 → w.nRW = 0#1 → OrigS OEL0S OEL0S B (f w).run) :
    OrigS OEL0S OEL0S B ((liftM (readReg ArmFull.Register.PSTATE : M ArmFull.ProcState) :
      ExceptT ε M ArmFull.ProcState) >>= f).run := by
  rw [liftM_bind_run]
  exact origS_readPSTATE_bind (fun a => (f a).run) hmr hf

/-! ## `ClosedCore` instances at `OEL0S` -/

theorem origSClosedES : EL0.ClosedCore (@OrigS OEL0S OEL0S OEL0S) := origSClosedE OEL0S ors_oel0S
theorem origSClosedTS : EL0.ClosedCore (@OrigS OEL0S OTT OTT) := origSClosedT OEL0S

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
