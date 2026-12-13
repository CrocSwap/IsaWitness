/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleTranslateDom
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleTranslateDom
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleDataMem
import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallGraph
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Pair
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.Oracle

/-!
# `IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallPure`: `LowEq`-preserving pure helpers &
    `AArch64_Abort` impossibility

Proves:
1. `LowEqPureAction`: zero-event, memory-preserving, `LowEq D`-preserving, deterministic-result
   paired execution for all pure public helpers inside release `Mem.Call` and `ProfOp` wrappers
   (`CreateAccDescExLDST`, `AArch64_UnalignedAccessFaults`, `HaveLSE2Ext`, `HaveMTE2Ext`,
   `HaveTME`, `HaveLRCPC3Ext`, `AllInAlignedQuantity`, `BigEndian`, `IsExclusiveLocal`,
   `IsExclusiveGlobal`, `SPESampleExtendedLoadStore`, `SPESetDataVirtualAddress`, `PMUEvent`).
2. `abort_noOk`: `AArch64_Abort` always unwinds via `AArch64_TakeException` and never returns `.ok`.
-/

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Kit.Closure

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

@[expose] public section

/-- A pure public SailM action: emits no events, leaves memory untouched, returns the same value
from any pair of `LowEq D` states, and preserves `LowEq D`. -/
def LowEqPureAction {α : Type} (m : SailM α) : Prop :=
  (∀ (D : Nat → Prop) (s1 s2 t1 t2 : State) (v1 v2 : α),
    LowEq D s1 s2 →
    m s1 = .ok v1 t1 →
    m s2 = .ok v2 t2 →
    v1 = v2 ∧ t1.events = s1.events ∧ t2.events = s2.events ∧
    t1.regs = s1.regs ∧ t2.regs = s2.regs ∧ t1.mem = s1.mem ∧ t2.mem = s2.mem ∧ LowEq D t1
        t2) ∧ True

theorem LowEqPureAction.ok {α : Type} {m : SailM α} (h : LowEqPureAction m) :
    ∀ (D : Nat → Prop) (s1 s2 t1 t2 : State) (v1 v2 : α),
      LowEq D s1 s2 →
      m s1 = .ok v1 t1 →
      m s2 = .ok v2 t2 →
      v1 = v2 ∧ t1.events = s1.events ∧ t2.events = s2.events ∧
      t1.regs = s1.regs ∧ t2.regs = s2.regs ∧ t1.mem = s1.mem ∧ t2.mem = s2.mem ∧ LowEq D t1 t2 :=
  h.1

private abbrev LowEqPureActionE {ε α : Type} (m : SailME ε α) : Prop :=
  LowEqPureAction (ExceptT.run m)

theorem lqp_pure {α : Type} (a : α) : LowEqPureAction (Pure.pure a : SailM α) :=
  ⟨fun _ _ _ _ _ _ _ hlow h1 h2 => by cases h1; cases h2
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlow⟩, trivial⟩

theorem lqp_throw {α : Type} (e : Sail.Error exception) : LowEqPureAction (throw e : SailM α) :=
  ⟨(fun _ _ _ _ _ _ _ _ h1 _ => by cases h1), trivial⟩

theorem lqp_bind {α β : Type} {x : SailM α} {k : α → SailM β}
    (hx : LowEqPureAction x) (hk : ∀ a, LowEqPureAction (k a)) :
    LowEqPureAction (x >>= k) := ⟨fun D s1 s2 t1 t2 b1 b2 hlow h1 h2 => by
  change EStateM.bind x k s1 = .ok b1 t1 at h1
  change EStateM.bind x k s2 = .ok b2 t2 at h2
  cases ox1 : x s1 with
  | error e u => simp [EStateM.bind, ox1] at h1
  | ok a1 u1 =>
    cases ox2 : x s2 with
    | error e u => simp [EStateM.bind, ox2] at h2
    | ok a2 u2 =>
      simp [EStateM.bind, ox1] at h1
      simp [EStateM.bind, ox2] at h2
      obtain ⟨rfl, he1, he2, hr1, hr2, hm1, hm2, hlowU⟩ := hx.ok D s1 s2 u1 u2 a1 a2 hlow ox1 ox2
      obtain ⟨hb, he1', he2', hr1', hr2', hm1', hm2', hlowT⟩ :=
        (hk a1).ok D u1 u2 t1 t2 b1 b2 hlowU h1 h2
      exact ⟨hb, he1'.trans he1, he2'.trans he2, hr1'.trans hr1, hr2'.trans hr2, hm1'.trans hm1,
             hm2'.trans hm2, hlowT⟩, trivial⟩

theorem lqp_map {α β : Type} (f : α → β) {x : SailM α} (hx : LowEqPureAction x) :
    LowEqPureAction (f <$> x) := ⟨fun D s1 s2 t1 t2 b1 b2 hlow h1 h2 => by
  change EStateM.map f x s1 = .ok b1 t1 at h1
  change EStateM.map f x s2 = .ok b2 t2 at h2
  cases ox1 : x s1 with
  | error e u => simp [EStateM.map, ox1] at h1
  | ok a1 u1 =>
    cases ox2 : x s2 with
    | error e u => simp [EStateM.map, ox2] at h2
    | ok a2 u2 =>
      simp [EStateM.map, ox1] at h1
      simp [EStateM.map, ox2] at h2
      rcases h1 with ⟨rfl, rfl⟩
      rcases h2 with ⟨rfl, rfl⟩
      obtain ⟨rfl, he1, he2, hr1, hr2, hm1, hm2, hlowT⟩ := hx.ok D s1 s2 u1 u2 a1 a2 hlow ox1 ox2
      exact ⟨rfl, he1, he2, hr1, hr2, hm1, hm2, hlowT⟩, trivial⟩

theorem lqp_ite {α : Type} (c : Prop) [Decidable c] {x y : SailM α}
    (hx : c → LowEqPureAction x) (hy : ¬ c → LowEqPureAction y) :
    LowEqPureAction (if c then x else y) := by
  split
  · next hc => exact hx hc
  · next hc => exact hy hc

private theorem lqpE_pure {ε α : Type} (a : α) : LowEqPureActionE (ε := ε) (Pure.pure a) :=
  lqp_pure (Except.ok a)

private theorem lqpE_early {ε α : Type} (e : ε) :
    LowEqPureActionE (ArmFull.SailME.throw e : SailME ε α) :=
  lqp_pure (Except.error (Sum.inr e))

private theorem lqpE_lift {ε α : Type} {m : SailM α} (hm : LowEqPureAction m) :
    LowEqPureActionE (ε := ε) (liftM m) :=
  lqp_map Except.ok hm

private theorem lqpE_run {α : Type} {m : SailME α α} (hm : LowEqPureActionE m) :
    LowEqPureAction (ArmFull.SailME.run m) := by
  unfold ArmFull.SailME.run PreSail.PreSailME.run
  refine lqp_bind hm fun result => ?_
  cases result with
  | ok a => exact lqp_pure a
  | error e =>
    cases e with
    | inl e => exact lqp_throw e
    | inr a => exact lqp_pure a

private theorem lqpE_exceptCont {ε α β : Type} (f : α → SailME ε β)
    (r : Except (Sail.Error exception ⊕ ε) α)
    (hf : ∀ a, LowEqPureActionE (f a)) :
    LowEqPureAction (ExceptT.bindCont f r) := by
  cases r with
  | error e => exact lqp_pure (Except.error e)
  | ok a => exact hf a

private theorem lqpE_bind {ε α β : Type} {x : SailME ε α} {k : α → SailME ε β}
    (hx : LowEqPureActionE x) (hk : ∀ a, LowEqPureActionE (k a)) :
    LowEqPureActionE (x >>= k) := by
  have eq : ExceptT.run (x >>= k) =
      (ExceptT.run x >>= fun result : Except (Sail.Error exception ⊕ ε) α =>
        match result with
        | .ok a => ExceptT.run (k a)
        | .error e => pure (.error e)) := by
    simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk]
    congr 1; funext result; cases result <;> rfl
  unfold LowEqPureActionE
  rw [eq]
  refine lqp_bind hx fun result => ?_
  cases result with
  | ok a => exact hk a
  | error e => exact lqp_pure (Except.error e)

private theorem lqpE_map {ε α β : Type} (f : α → β) {x : SailME ε α}
    (hx : LowEqPureActionE x) : LowEqPureActionE (f <$> x) := by
  change LowEqPureAction (ExceptT.run (f <$> x : SailME ε β))
  have eq : ExceptT.run (f <$> x : SailME ε β) =
      (ExceptT.run x >>= fun result : Except (Sail.Error exception ⊕ ε) α =>
        pure (result.map f)) := by
    simp only [Functor.map, ExceptT.map, ExceptT.run, ExceptT.mk]
    congr 1; funext result; cases result <;> rfl
  rw [eq]
  exact lqp_bind hx (fun a => lqp_pure (a.map f))

private theorem lqpE_ite {ε α : Type} (c : Prop) [Decidable c] {x y : SailME ε α}
    (hx : c → LowEqPureActionE x) (hy : ¬ c → LowEqPureActionE y) :
    LowEqPureActionE (if c then x else y) := by
  split
  · next hc => exact hx hc
  · next hc => exact hy hc

private theorem lqp_forIn {β : Type} (range : IntRange) (init : β)
    (body : Int → β → SailM (ForInStep β)) (hb : ∀ i v, LowEqPureAction (body i v)) :
    LowEqPureAction (forIn range init body) := by
  have hloop : ∀ (v : β) (idx : Int) (al : (idx - range.start) % range.step = 0),
      LowEqPureAction (IntRange.forIn'.loop range (fun i _ v => body i v) v idx al) := by
    intro v idx al
    induction v, idx, al using IntRange.forIn'.loop.induct range with
    | case1 v idx al mem ih =>
      rw [IntRange.forIn'.loop.eq_1, dite_eq_left mem]
      exact lqp_bind (hb idx v) fun
        | .done a => lqp_pure a
        | .yield a => ih a
    | case2 v idx al out =>
      rw [IntRange.forIn'.loop.eq_1, dite_eq_right out]
      exact lqp_pure v
  exact hloop init range.start (by simp)

private theorem lqpE_forIn {ε β : Type} (range : IntRange) (init : β)
    (body : Int → β → SailME ε (ForInStep β)) (hb : ∀ i v, LowEqPureActionE (body i v)) :
    LowEqPureActionE (forIn range init body) := by
  have hloop : ∀ (v : β) (idx : Int) (al : (idx - range.start) % range.step = 0),
      LowEqPureActionE (IntRange.forIn'.loop range (fun i _ v => body i v) v idx al) := by
    intro v idx al
    induction v, idx, al using IntRange.forIn'.loop.induct range with
    | case1 v idx al mem ih =>
      rw [IntRange.forIn'.loop.eq_1, dite_eq_left mem]
      exact lqpE_bind (hb idx v) fun
        | .done a => lqpE_pure a
        | .yield a => ih a
    | case2 v idx al out =>
      rw [IntRange.forIn'.loop.eq_1, dite_eq_right out]
      exact lqpE_pure v
  exact hloop init range.start (by simp)

theorem lqp_occLabel (site : Nat) : LowEqPureAction (ArmFull.occLabel site : SailM ChoiceLabel) :=
  ⟨fun D s1 s2 t1 t2 v1 v2 hlow h1 h2 => by
    obtain ⟨l, s1', s2', h1', h2', he1, he2, hlow'⟩ := occLabel_lowEq site D s1 s2 hlow
    have h1eq : v1 = l ∧ t1 = s1' := by
      change (PreSail.occLabel site : SailM _) s1 = .ok v1 t1 at h1
      rw [h1'] at h1; cases h1; exact ⟨rfl, rfl⟩
    have h2eq : v2 = l ∧ t2 = s2' := by
      change (PreSail.occLabel site : SailM _) s2 = .ok v2 t2 at h2
      rw [h2'] at h2; cases h2; exact ⟨rfl, rfl⟩
    rcases h1eq with ⟨rfl, rfl⟩
    rcases h2eq with ⟨rfl, rfl⟩
    have hr1 : t1.regs = s1.regs := by
      simp only [PreSail.occLabel, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet] at h1'
      cases h1'; rfl
    have hr2 : t2.regs = s2.regs := by
      simp only [PreSail.occLabel, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet] at h2'
      cases h2'; rfl
    have hm1 : t1.mem = s1.mem := by
      simp only [PreSail.occLabel, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet] at h1'
      cases h1'; rfl
    have hm2 : t2.mem = s2.mem := by
      simp only [PreSail.occLabel, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet] at h2'
      cases h2'; rfl
    exact ⟨rfl, he1, he2, hr1, hr2, hm1, hm2, hlow'⟩, trivial⟩

theorem lqp_assert (test : Bool) (msg : String) :
    LowEqPureAction (ArmFull.assert test msg : SailM PUnit) :=
  ⟨fun _ _ _ _ _ _ _ hlow h1 h2 => by
    cases test with
    | false => cases h1
    | true =>
      simp only [ArmFull.assert, PreSail.assert, pure] at h1 h2
      cases h1; cases h2
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlow⟩, trivial⟩

theorem lqp_choose_bool (l : ChoiceLabel) :
    LowEqPureAction (ArmFull.undefined_bool_at l () : SailM Bool) :=
  ⟨fun D s1 s2 t1 t2 v1 v2 hlow h1 h2 => by
    simp only [ArmFull.undefined_bool_at, PreSail.undefined_bool_at, PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get, Bind.bind, EStateM.bind, Pure.pure,
          EStateM.pure] at h1 h2
    cases h1; cases h2
    have hcs : s1.choiceState = s2.choiceState := by
      simpa using congrArg (fun s : State => s.choiceState) hlow.rest
    exact ⟨congrArg (oracleChoiceSource.chooseAt .bool l) hcs, rfl, rfl, rfl, rfl, rfl, rfl, hlow⟩,
        trivial⟩

theorem lqp_choose_bv (l : ChoiceLabel) (n : Nat) :
    LowEqPureAction (ArmFull.undefined_bitvector_at l n : SailM (BitVec n)) :=
  ⟨fun D s1 s2 t1 t2 v1 v2 hlow h1 h2 => by
    simp only [ArmFull.undefined_bitvector_at, PreSail.undefined_bitvector_at, PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get, Bind.bind, EStateM.bind, Pure.pure,
          EStateM.pure] at h1 h2
    cases h1; cases h2
    have hcs : s1.choiceState = s2.choiceState := by
      simpa using congrArg (fun s : State => s.choiceState) hlow.rest
    exact ⟨congrArg (oracleChoiceSource.chooseAt _ l) hcs, rfl, rfl, rfl, rfl, rfl, rfl, hlow⟩,
        trivial⟩

theorem lqp_choose_int (l : ChoiceLabel) :
    LowEqPureAction (ArmFull.undefined_int_at l () : SailM Int) :=
  ⟨fun D s1 s2 t1 t2 v1 v2 hlow h1 h2 => by
    simp only [ArmFull.undefined_int_at, PreSail.undefined_int_at, PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get, Bind.bind, EStateM.bind, Pure.pure,
          EStateM.pure] at h1 h2
    cases h1; cases h2
    have hcs : s1.choiceState = s2.choiceState := by
      simpa using congrArg (fun s : State => s.choiceState) hlow.rest
    exact ⟨congrArg (oracleChoiceSource.chooseAt .int l) hcs, rfl, rfl, rfl, rfl, rfl, rfl, hlow⟩,
        trivial⟩

theorem lqp_choose_range (l : ChoiceLabel) (lo hi : Int) :
    LowEqPureAction (ArmFull.undefined_range_at l lo hi : SailM Int) :=
  ⟨(fun D s1 s2 t1 t2 v1 v2 hlow h1 h2 => by
    unfold ArmFull.undefined_range_at PreSail.undefined_range_at at h1 h2
    by_cases hle : lo ≤ hi
    · simp only [hle, PreSail.chooseAt, get, getThe, MonadStateOf.get, Bind.bind,
                 Pure.pure] at h1 h2
      cases h1; cases h2
      have hcs : s1.choiceState = s2.choiceState := by
        simpa using congrArg (fun s : State => s.choiceState) hlow.rest
      exact ⟨congrArg (fun cs => lo +
                       (oracleChoiceSource.chooseAt (.fin (hi - lo).toNat) l cs).val) hcs,
        rfl, rfl, rfl, rfl, rfl, rfl, hlow⟩
    · simp only [hle] at h1; cases h1), trivial⟩

theorem lqp_internal_pick_at {α : Type} (l : ChoiceLabel) (xs : List α) :
    LowEqPureAction (ArmFull.internal_pick_at l xs : SailM α) :=
  ⟨fun D s1 s2 t1 t2 v1 v2 hlow h1 h2 => by
    unfold ArmFull.internal_pick_at PreSail.internal_pick_at at h1 h2
    cases xs with
    | nil => cases h1
    | cons a tl =>
      simp only [PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
        Bind.bind, EStateM.bind, Pure.pure, EStateM.pure] at h1 h2
      cases h1; cases h2
      have hcs : s1.choiceState = s2.choiceState := by
        simpa using congrArg (fun s : State => s.choiceState) hlow.rest
      exact ⟨congrArg
          (fun cs => (a :: tl).get (oracleChoiceSource.chooseAt (.fin tl.length) l cs)) hcs,
        rfl, rfl, rfl, rfl, rfl, rfl, hlow⟩, trivial⟩

theorem lqp_readReg {α : Type} (r : RegisterRef Regs α)
    (hpub : ∀ a b : Regs, UserContentRegsEq a b → r.get a = r.get b) :
    LowEqPureAction (ArmFull.readReg r : SailM α) :=
  ⟨fun D s1 s2 t1 t2 v1 v2 hlow h1 h2 => by
    simp only [ArmFull.readReg, PreSail.readReg, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, pure, EStateM.pure, Bind.bind] at h1 h2
    cases h1; cases h2
    exact ⟨hpub s1.regs s2.regs hlow.regs, rfl, rfl, rfl, rfl, rfl, rfl, hlow⟩, trivial⟩

private theorem lqp_bank64 (reg : Bank_BitVec_64)
    (tpidr : reg ≠ .TPIDR_EL0) (tpidr2 : reg ≠ .TPIDR2_EL0)
    (spsr1 : reg ≠ .SPSR_EL1) (spsr2 : reg ≠ .SPSR_EL2) :
    LowEqPureAction (ArmFull.readReg (Regs.ref_BitVec_64 reg) : SailM (BitVec 64)) := by
  apply lqp_readReg
  intro a b h
  have get := congrArg (fun r : Regs => r.bank_BitVec_64 reg) h
  change a.bank_BitVec_64 reg = b.bank_BitVec_64 reg
  simpa only [userContentOf, Register.TPIDR_EL0, Register.TPIDR2_EL0, Register.SPSR_EL1,
              Register.SPSR_EL2,
    Regs.ref_BitVec_64, RegMap.set, tpidr, tpidr2, spsr1, spsr2,
    Ne.symm tpidr, Ne.symm tpidr2, Ne.symm spsr1, Ne.symm spsr2, ite_false, dite_false]
        using get.symm

private theorem lqp_bankBool (reg : Bank_Bool) :
    LowEqPureAction (ArmFull.readReg (Regs.ref_Bool reg) : SailM Bool) := by
  apply lqp_readReg
  intro a b h
  exact (congrArg (fun r : Regs => r.bank_Bool reg) h).symm

private theorem lqp_bankInt (reg : Bank_Int) :
    LowEqPureAction (ArmFull.readReg (Regs.ref_Int reg) : SailM Int) := by
  apply lqp_readReg
  intro a b h
  exact (congrArg (fun r : Regs => r.bank_Int reg) h).symm


private theorem lqp_bank32 (reg : Bank_BitVec_32) :
    LowEqPureAction (ArmFull.readReg (Regs.ref_BitVec_32 reg) : SailM (BitVec 32)) := by
  apply lqp_readReg
  intro a b h
  exact (congrArg (fun r : Regs => r.bank_BitVec_32 reg) h).symm

private theorem lqp_featureImpl :
    LowEqPureAction (ArmFull.readReg Register.FeatureImpl : SailM (Vector Bool 259)) := by
  apply lqp_readReg
  intro a b h
  exact (congrArg Register.FeatureImpl.get h).symm

private theorem lqp_tstate :
    LowEqPureAction (ArmFull.readReg Register.TSTATE : SailM TMState) := by
  apply lqp_readReg
  intro a b h
  exact (congrArg Register.TSTATE.get h).symm

private theorem lqp_bank128 (reg : Bank_BitVec_128) :
    LowEqPureAction (ArmFull.readReg (Regs.ref_BitVec_128 reg) : SailM (BitVec 128)) := by
  apply lqp_readReg
  intro a b h
  exact (congrArg (fun r : Regs => r.bank_BitVec_128 reg) h).symm

private theorem lqp_pstateBind {α : Type} {k : ProcState → SailM α}
    (hign : ∀ p, k { p with N := 0#1, Z := 0#1, C := 0#1, V := 0#1, TCO := 0#1, DIT := 0#1,
                            SSBS := 0#1 } = k p)
    (hk : ∀ p, LowEqPureAction (k p)) :
    LowEqPureAction ((ArmFull.readReg Register.PSTATE : SailM ProcState) >>= k) :=
      ⟨fun D s1 s2 t1 t2 v1 v2 hlow h1 h2 => by
  simp only [Bind.bind, EStateM.bind, ArmFull.readReg, PreSail.readReg, get, getThe,
    MonadStateOf.get, EStateM.get, pure, EStateM.pure] at h1 h2
  have hp : { Register.PSTATE.get s1.regs with N :=
    0#1, Z := 0#1, C := 0#1, V := 0#1, TCO := 0#1, DIT := 0#1, SSBS := 0#1 } =
      { Register.PSTATE.get s2.regs with N :=
        0#1, Z := 0#1, C := 0#1, V := 0#1, TCO := 0#1, DIT := 0#1, SSBS := 0#1 } := by
    have hps := congrArg Register.PSTATE.get hlow.regs
    simp only [userContentOf, Register.PSTATE] at hps
    have h1' := congrArg (fun p : ProcState => { p with N := 0#1, Z := 0#1, C := 0#1, V := 0#1,
                                                        TCO := 0#1, DIT := 0#1, SSBS := 0#1 }) hps
    simpa using h1'.symm
  rw [← hign (Register.PSTATE.get s1.regs)] at h1
  rw [← hign (Register.PSTATE.get s2.regs), ← hp] at h2
  exact (hk _).ok D s1 s2 t1 t2 v1 v2 hlow h1 h2, trivial⟩

private theorem lqp_pstateBindE {ε α : Type} {k : ProcState → SailME ε α}
    (hign : ∀ p, k { p with N := 0#1, Z := 0#1, C := 0#1, V := 0#1, TCO := 0#1, DIT := 0#1,
                            SSBS := 0#1 } = k p)
    (hk : ∀ p, LowEqPureActionE (k p)) :
    LowEqPureActionE ((liftM (ArmFull.readReg Register.PSTATE) : SailME ε ProcState) >>= k) := by
  have eq : ExceptT.run ((liftM (ArmFull.readReg Register.PSTATE) : SailME ε ProcState) >>= k) =
      ((ArmFull.readReg Register.PSTATE : SailM ProcState) >>= fun p => ExceptT.run (k p)) := by
    funext s
    simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, liftM, monadLift,
      MonadLift.monadLift, ExceptT.lift, Functor.map, EStateM.map, EStateM.bind,
      ArmFull.readReg, PreSail.readReg, get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, ExceptT.bindCont]
  unfold LowEqPureActionE
  rw [eq]
  exact lqp_pstateBind (fun p => congrArg ExceptT.run (hign p)) hk

end

macro "lqp_step" : tactic => `(tactic| repeat'
  first
  | (intro x)
  | ev_beta
  | ev_jp
  | ev_hyp
  | ev_known LQPLeaf
  | (ev_head ExceptT.bindCont; refine lqpE_exceptCont _ _ ?_)
  | (ev_head run Bind.bind; first
      | (refine lqp_pstateBindE ?_ ?_; · intro p; rfl)
      | refine lqpE_bind ?_ (fun _ => ?_))
  | (ev_head Bind.bind; first
      | (refine lqp_pstateBindE ?_ ?_; · intro p; rfl)
      | (refine lqp_pstateBind ?_ ?_; · intro p; rfl)
      | refine lqpE_bind ?_ (fun _ => ?_)
      | refine lqp_bind ?_ (fun _ => ?_))
  | (ev_head ArmFull.SailME.run; refine lqpE_run ?_)
  | (ev_head run ArmFull.SailME.throw; exact lqpE_early _)
  | (ev_head ArmFull.SailME.throw; exact lqpE_early _)
  | (ev_head run liftM; refine lqpE_lift ?_)
  | (ev_head liftM; refine lqpE_lift ?_)
  | (ev_head run Functor.map; refine lqpE_map _ ?_)
  | (ev_head Functor.map; first | refine lqpE_map _ ?_ | refine lqp_map _ ?_)
  | (ev_head run ForIn.forIn; refine lqpE_forIn _ _ _ (fun _ _ => ?_))
  | (ev_head ForIn.forIn; first
      | refine lqpE_forIn _ _ _ (fun _ _ => ?_)
      | refine lqp_forIn _ _ _ (fun _ _ => ?_))
  | (ev_head run ite; refine lqpE_ite _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head ite; first
      | refine lqpE_ite _ (fun _ => ?_) (fun _ => ?_)
      | refine lqp_ite _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head dite; split)
  | (ev_head run dite; split)
  | exact lqpE_pure _
  | exact lqp_pure _
  | exact lqp_throw _
  | (ev_head ArmFull.occLabel; exact lqp_occLabel _)
  | (ev_head ArmFull.assert; exact lqp_assert _ _)
  | (ev_head ArmFull.undefined_bool_at; exact lqp_choose_bool _)
  | (ev_head ArmFull.undefined_bitvector_at; exact lqp_choose_bv _ _)
  | (ev_head ArmFull.undefined_int_at; exact lqp_choose_int _)
  | (ev_head ArmFull.undefined_range_at; exact lqp_choose_range _ _ _)
  | (ev_head ArmFull.internal_pick_at; exact lqp_internal_pick_at _ _)
  | exact lqp_bank128 _
  | exact lqp_bank32 _
  | exact lqp_featureImpl
  | exact lqp_tstate
  | exact lqp_bankInt _
  | exact lqp_bankBool _
  | exact lqp_bank64 _ (by decide) (by decide) (by decide) (by decide)
  | (refine lqp_readReg _ ?_; intro a b h; exact (congrArg _ h).symm)
  | (split <;> try subst_vars)
  | ev_casesOn
  | ev_cases
  | ev_asrun
  | ev_unfold_head)

@[expose] public section

#scoped_call_slice ArmFull.Functions.CreateAccDescExLDST
  using LowEqPureAction as LQPLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 100 by lqp_step

#scoped_call_slice ArmFull.Functions.AArch64_UnalignedAccessFaults
  using LowEqPureAction as LQPLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 100 by lqp_step

#scoped_call_slice ArmFull.Functions.HaveLSE2Ext
  using LowEqPureAction as LQPLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 50 by lqp_step

#scoped_call_slice ArmFull.Functions.HaveMTE2Ext
  using LowEqPureAction as LQPLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 50 by lqp_step

#scoped_call_slice ArmFull.Functions.HaveTME
  using LowEqPureAction as LQPLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 50 by lqp_step

#scoped_call_slice ArmFull.Functions.HaveLRCPC3Ext
  using LowEqPureAction as LQPLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 50 by lqp_step

#scoped_call_slice ArmFull.Functions.AllInAlignedQuantity
  using LowEqPureAction as LQPLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 50 by lqp_step

#scoped_call_slice ArmFull.Functions.BigEndian
  using LowEqPureAction as LQPLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 50 by lqp_step

#scoped_call_slice ArmFull.Functions.IsExclusiveLocal
  using LowEqPureAction as LQPLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 50 by lqp_step

#scoped_call_slice ArmFull.Functions.IsExclusiveGlobal
  using LowEqPureAction as LQPLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 50 by lqp_step

#scoped_call_slice ArmFull.Functions.ConstrainUnpredictableBool
  using LowEqPureAction as LQPLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 50 by lqp_step

#scoped_call_slice ArmFull.Functions.EffectiveTBI
  using LowEqPureAction as LQPLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 50 by lqp_step

#scoped_call_slice ArmFull.Functions.HaveMTEStoreOnlyExt
  using LowEqPureAction as LQPLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 50 by lqp_step

#scoped_call_slice ArmFull.Functions.StoreOnlyTagCheckingEnabled
  using LowEqPureAction as LQPLeaf reusing []
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean]
  take 50 by lqp_step

set_option maxHeartbeats 8000000 in
theorem lqp_impdef_bool (x : String) : LowEqPureAction (__IMPDEF_boolean x) := by
  unfold __IMPDEF_boolean ImpDefBool
  lqp_step
  all_goals (apply lqp_readReg; intro _ _ h; change _ = userContentOf _ _ at h; rw [h]; rfl)

/-- `CreateAccDescExLDST` sets `acc.el = EL0` whenever `(Register.PSTATE.get s.regs).EL = EL0`. -/
theorem createAccDescExLDST_el0 (memop : MemOp) (acqrel tagchecked : Bool)
    {s t : State} {acc : AccessDescriptor}
    (hel : (Register.PSTATE.get s.regs).EL = EL0)
    (h : CreateAccDescExLDST memop acqrel tagchecked s = .ok acc t) :
    acc.el = EL0 := by
  unfold CreateAccDescExLDST at h
  simp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure] at h
  cases o1 : NewAccDesc .AccessType_GPR s with
  | error e u => rw [o1] at h; cases h
  | ok a0 u1 =>
    rw [o1] at h; dsimp only at h
    have ha0 : a0.el = EL0 := by
      unfold NewAccDesc at o1
      simp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure] at o1
      cases ol : ArmFull.occLabel 769 s with
      | error e u => rw [ol] at o1; dsimp only at o1; cases o1
      | ok lbl u0a =>
        rw [ol] at o1; dsimp only at o1
        have hru0a : u0a.regs = s.regs := by
          have hl := (lqp_occLabel 769).ok (fun _ => False) s s u0a u0a lbl lbl
              (⟨UserContentRegsEq.refl s.regs, fun _ _ => rfl, rfl⟩) ol ol
          exact hl.2.2.2.1
        cases ou : undefined_AccessDescriptor lbl () u0a with
        | error e u => rw [ou] at o1; dsimp only at o1; cases o1
        | ok ad0 u0 =>
          rw [ou] at o1; dsimp only at o1
          have hru0 : u0.regs = s.regs := by
            have hl := (LQPLeaf.ArmFull.Functions.undefined_AccessDescriptor lbl ()).ok
              (fun _ => False) u0a u0a u0 u0 ad0 ad0 (⟨UserContentRegsEq.refl u0a.regs,
                                                       fun _ _ => rfl, rfl⟩) ou ou
            exact hl.2.2.2.1.trans hru0a
          simp only [ArmFull.readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
            Bind.bind, EStateM.bind, EStateM.get, EStateM.pure, pure, hru0, hel] at o1
          cases os : SecurityStateAtEL EL0 u0 with
          | error e u => rw [os] at o1; dsimp only at o1; cases o1
          | ok ss u2 =>
            rw [os] at o1; dsimp only at o1
            cases om : GenMPAMcurEL .AccessType_GPR u2 with
            | error e u => rw [om] at o1; dsimp only at o1; cases o1
            | ok mp u3 =>
              rw [om] at o1; dsimp only at o1
              cases o1; rfl
    cases ot : HaveTME () u1 with
    | error e u => rw [ot] at h; cases h
    | ok b u2 =>
      rw [ot] at h; dsimp only at h
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases h; exact ha0
      | true =>
        simp only [↓reduceIte, ArmFull.readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
          Bind.bind, EStateM.bind, EStateM.get, EStateM.pure, pure] at h
        cases h; exact ha0

end
end IsaWitness.Std.Leak
