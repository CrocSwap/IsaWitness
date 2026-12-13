/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.BACongr
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! `AArch64_BranchAddr` at a target level reads only `baR` (oracle-independent), composed from
  per-callee `read_congr … dropping choice`. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Tools.ReadCongr
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

theorem baR_of_rmte (a b : State) (h : rmte a = rmte b) : baR a = baR b := by
  simp only [rmte, Prod.mk.injEq] at h; simp only [baR, h.1]

/-- Composition of read congruences along a bind whose first step is read-only (keeps `rmte`). -/
theorem okc_bind {α β : Type} (x : SailM α) (k : α → SailM β) (a b : State)
    (hx : OkCongr (x a) (x b)) (fx : Kit.Core.ObservationFrame.Preserves rmte x)
    (hk : ∀ v a' b', baR a' = baR b' → OkCongr (k v a') (k v b')) (hab : baR a = baR b) :
    OkCongr ((x >>= k) a) ((x >>= k) b) := by
  intro v t h
  obtain ⟨w, ta, hxa, hka⟩ := bind_ok h
  obtain ⟨tb, hxb⟩ := hx w ta hxa
  have ra := fx a; rw [hxa] at ra
  have rb := fx b; rw [hxb] at rb
  have hab' : baR ta = baR tb := (baR_of_rmte _ _ ra).trans (hab.trans (baR_of_rmte _ _ rb).symm)
  obtain ⟨t', hk'⟩ := hk w ta tb hab' v t hka
  exact ⟨t', by simp only [bind, EStateM.bind, hxb]; exact hk'⟩

theorem okc_pure {α : Type} (v : α) (a b : State) : OkCongr ((pure v : SailM α) a) ((pure v : SailM
    α) b) := by
  intro w t h
  simp [pure, EStateM.pure] at h
  exact ⟨b, by simp [pure, EStateM.pure, h.1]⟩

theorem okc_assert_bind {β : Type} (c : Bool) (m : String) (k : Unit → SailM β) (a b : State)
    (hk : ∀ a' b', baR a' = baR b' → OkCongr (k () a') (k () b')) (hab : baR a = baR b) :
    OkCongr ((ArmFull.assert c m >>= k) a) ((ArmFull.assert c m >>= k) b) := by
  cases c
  · intro v t h
    simp [ArmFull.assert, PreSail.assert, bind, EStateM.bind, throw, throwThe, MonadExceptOf.throw,
        EStateM.throw,
      PreSail.sailThrow, sailThrow] at h
  · intro v t h
    simp [ArmFull.assert, PreSail.assert, bind, EStateM.bind, pure, EStateM.pure] at h ⊢
    exact hk a b hab v t h

source_projection_frame addrTop_rmte : fun (va : BitVec 64) (el : BitVec 2) =>
    AddrTop va true el using rmte

theorem s1tr_ne0 (el : BitVec 2) (hel : el ≠ 0#2) : S1TranslationRegime el = pure el := by
  have h0 : (el != EL0) = true := by simp only [EL0, bne_iff_ne, ne_eq]; exact hel
  unfold S1TranslationRegime; simp only [h0, ite_true]

theorem addrTop_congr (va : BitVec 64) (el : BitVec 2) (hel : el ≠ 0#2) (a b : State) (hab : baR a =
    baR b) :
    OkCongr (AddrTop va true el a) (AddrTop va true el b) := by
  simp only [AddrTop, s1tr_ne0 el hel, pure_bind]
  refine okc_bind _ _ a b ?_ (hvB_rmte el) ?_ hab
  · have := hab; simp only [baR, Prod.mk.injEq] at this
    exact hvB_congr el a b this.2.2.1
  · intro w0 a1 b1 h1
    refine okc_assert_bind _ _ _ a1 b1 ?_ h1
    intro a2 b2 h2
    refine okc_bind _ _ a2 b2 ?_ (euB_rmte el) ?_ h2
    · have := h2; simp only [baR, Prod.mk.injEq] at this
      obtain ⟨hEL, hnRW, hF, h3, hS, hH, -, -, -⟩ := this
      exact euB_congr el a2 b2 hnRW h3 hS hH hEL hF
    · intro w1 a3 b3 h3
      cases w1
      · simp only [Bool.false_eq_true, ite_false]
        refine okc_bind _ _ a3 b3 ?_ (tbiB_rmte va el) (fun _ _ _ _ => okc_pure _ _ _) h3
        have := h3; simp only [baR, Prod.mk.injEq] at this
        obtain ⟨hEL, hnRW, hF, h3', hS, hH, t1, t2, t3⟩ := this
        exact tbiB_congr va el hel a3 b3 t3 t1 hS h3' t2 hH hF
      · simp only [ite_true]; exact okc_pure _ _ _

/-- `AArch64_BranchAddr` at a target level reads only `baR`, whatever the oracle. -/
theorem branchAddr_congr (va : BitVec 64) (el : BitVec 2) (hel : el ≠ 0#2) (a b : State) (hab : baR
    a = baR b) :
    OkCongr (AArch64_BranchAddr va el a) (AArch64_BranchAddr va el b) := by
  unfold AArch64_BranchAddr
  refine okc_bind _ _ a b ?_ uaB_rmte ?_ hab
  · have := hab; simp only [baR, Prod.mk.injEq] at this
    exact uaB_congr a b this.2.1 this.2.2.1
  · intro w0 a1 b1 h1
    refine okc_assert_bind _ _ _ a1 b1 ?_ h1
    intro a2 b2 h2
    refine okc_bind _ _ a2 b2 (addrTop_congr va el hel a2 b2 h2) (addrTop_rmte va el) ?_ h2
    intro msbit a3 b3 h3
    split
    · exact okc_pure _ _ _
    · refine okc_assert_bind _ _ _ a3 b3 ?_ h3
      intro a4 b4 h4
      split
      · simp only [pure_bind]; exact okc_pure _ _ _
      · simp only [bind_assoc, pure_bind]
        refine okc_bind _ _ a4 b4 ?_ ihB_rmte (fun _ _ _ _ => ?_) h4
        · have := h4; simp only [baR, Prod.mk.injEq] at this
          obtain ⟨hEL, hnRW, hF, h3', hS, hH, -, -, -⟩ := this
          exact ihB_congr a4 b4 hH h3' hS hEL hF
        · exact okc_pure _ _ _

end IsaWitness.Std.Exception
