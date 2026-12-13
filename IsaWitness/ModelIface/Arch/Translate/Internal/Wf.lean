module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Wf
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Defs.Wf
import IsaWitness.ModelIface.Arch.Translate.Defs.Wf
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.ModelIface.Arch.Translate.Internal.Props
public import IsaWitness.Arch.Interface.Translate.View

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate
theorem OkAll.bind' {α β : Type} {x : SailM α} {f : α → SailM β} {Q : α → Prop} {P : β → Prop}
    (hx : OkAll x Q) (hf : ∀ a, Q a → OkAll (f a) P) : OkAll (x >>= f) P := by
  intro s v s' hr
  simp only [Bind.bind, EStateM.bind] at hr
  split at hr
  · rename_i a s1 h1
    exact hf a (hx _ _ _ h1) _ _ _ hr
  · cases hr


theorem OkAll.pure {α : Type} {P : α → Prop} {v : α} (h : P v) : OkAll (Pure.pure v : SailM α) P :=
    by
  intro s w s' hr; cases hr; exact h

theorem OkAll.bind {α β : Type} {x : SailM α} {f : α → SailM β} {P : β → Prop}
    (hf : ∀ a, OkAll (f a) P) : OkAll (x >>= f) P := by
  intro s v s' hr
  simp only [Bind.bind, EStateM.bind] at hr
  split at hr
  · exact hf _ _ _ _ hr
  · cases hr


theorem OkAll.ite {α : Type} {c : Prop} [Decidable c] {x y : SailM α} {P : α → Prop}
    (hx : OkAll x P) (hy : OkAll y P) : OkAll (if c then x else y) P := by
  split <;> assumption

theorem OkAll.runVal {α : Type} {m : SailM α} {P : α → Prop} (h : OkAll m P) {s : State} {v : α}
    (hv : runVal m s = some v) : P v := by
  unfold IsaWitness.Std.Translate.runVal at hv
  split at hv
  · cases hv; exact h _ _ _ (by assumption)
  · cases hv

theorem minTxSZ_okAll (regime : Regime) (d128 ds : BitVec 1) (tgx : TGx) :
    OkAll (AArch64_S1MinTxSZ regime d128 ds tgx) (fun m => 8 ≤ m) := by
  unfold AArch64_S1MinTxSZ
  refine OkAll.bind fun _ => ?_
  refine OkAll.ite (OkAll.pure (by split <;> omega)) ?_
  refine OkAll.bind fun _ => ?_
  exact OkAll.pure (by split <;> omega)

theorem maxTxSZ_okAll (tgx : TGx) : OkAll (AArch64_MaxTxSZ tgx) (fun m => m ≤ 48) := by
  unfold AArch64_MaxTxSZ
  refine OkAll.bind fun b => ?_
  exact OkAll.pure (by cases b <;> cases tgx <;> simp)
theorem OkAll.assert {α : Type} {c : Bool} {msg : String} {x : SailM α} {P : α → Prop}
    (h : c = true → OkAll x P) : OkAll (ArmFull.assert c msg >>= fun _ => x) P := by
  intro s v s' hr
  cases c
  · simp [ArmFull.assert, PreSail.assert, Bind.bind, EStateM.bind, throw, throwThe,
      MonadExceptOf.throw,
      EStateM.throw] at hr
  · simp [ArmFull.assert, PreSail.assert, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure] at hr
    exact h rfl _ _ _ hr

theorem paMax_okAll : OkAll (AArch64_PAMax ()) (fun m => 32 ≤ m) := by
  unfold AArch64_PAMax
  refine OkAll.bind fun p => OkAll.assert fun hp => OkAll.pure ?_
  simp at hp
  omega

theorem pas_okAll (d128 : BitVec 1) (ps : BitVec 3) (tgx : TGx) :
    OkAll (AArch64_PhysicalAddressSize d128 ps tgx) (fun m => 32 ≤ m) := by
  have hps : ∀ p : BitVec 3, 32 ≤ (match p with
      | 0#3 => (32 : Int) | 1#3 => 36 | 2#3 => 40 | 3#3 => 42
      | 4#3 => 44 | 5#3 => 48 | 6#3 => 52 | _ => 56) := by
    intro p; split <;> omega
  unfold AArch64_PhysicalAddressSize
  refine OkAll.bind fun _ => ?_
  refine OkAll.bind fun w => ?_
  have pm : ∀ k : Int, 32 ≤ k → OkAll (do let w ← AArch64_PAMax (); pure (min k w)) (fun m =>
      32 ≤ m) :=
    fun k hk => OkAll.bind' paMax_okAll fun p hp => OkAll.pure (by omega)
  refine OkAll.bind' (Q := fun m => 32 ≤ m) ?_ fun mx hmx => OkAll.pure ?_
  · refine OkAll.ite ?_ paMax_okAll
    refine OkAll.bind fun w3 => OkAll.ite (pm 48 (by omega)) ?_
    exact OkAll.bind fun w5 => OkAll.ite (pm 48 (by omega)) (pm 52 (by omega))
  · split <;> omega

theorem granuleBits_le (tgx : TGx) : granuleBits tgx ≤ 16 := by
  cases tgx <;> simp [granuleBits]

/-- Every configuration `cfgAt` produces is well formed (discharges `Cfg.WF` in P10 / P11). -/
theorem cfgAt_wf {s : State} {va : BitVec 64} {c : Cfg} (h : cfgAt s va = some c) : c.WF := by
  unfold cfgAt at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, need, Option.pure_def] at h
  obtain ⟨regime, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, wp, -, -, -, h⟩ := h
  split at h <;>
  · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, -, _, -, -, -, _, -, _, -, -, -, minTx, hmin, maxTx, hmax, hb, hd, h⟩ := h
    obtain ⟨_, -, _, -, _, -, _, -, _, -, oa, hoa, h⟩ := h
    repeat (obtain ⟨_, -, h⟩ := h)
    have h32 := (pas_okAll _ _ _).runVal hoa
    have hd' : minTx ≤ (wp.txsz.toNat : Int) ∧ (wp.txsz.toNat : Int) ≤ maxTx := by
      rcases Decidable.em (minTx ≤ (wp.txsz.toNat : Int) ∧ (wp.txsz.toNat : Int) ≤ maxTx) with
          hp | hn
      · exact hp
      · simp [hn] at hd
    have h8 := (minTxSZ_okAll _ _ _ _).runVal hmin
    have h48 := (maxTxSZ_okAll _).runVal hmax
    have hg := granuleBits_le wp.tgx
    refine ⟨by simp; omega, ?_, ?_⟩
    · simp only [Cfg.iaBits]
      omega
    · simp only
      omega
end IsaWitness.Std.Translate.Proof
