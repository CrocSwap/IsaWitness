/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTraceDistance
public import IsaWitness.Chip.GB10.SveStoreNoRead
public import IsaWitness.Chip.GB10.SveByteCut
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.OutcomeDefs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
theorem gb10_sve_commit_order {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {w₂ : BitVec 32} {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some w₂)
    (p₂ : Pattern model) (hp₂ : p₂ ∈ patterns)
    (hit₂ : w₂ &&& p₂.descriptor.mask = p₂.descriptor.value)
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂) :
    (p.key = st1bBrKey ∨ p.key = st1bBiKey) →
    (p₂.key = st1bBrKey ∨ p₂.key = st1bBiKey) →
    let project := fun a : Option Nat => BitVec.ofNat 64 (a.getD 0)
    let obs := fun a b : State => (dataVATraceV3 (eventDelta a b)).map fun r =>
      (r.2.2,project r.1,r.2.1)
    let flat := fun xs : List (Bool × BitVec 64 × Nat) => xs.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    ∀ m n,
      let xs := (flat (obs s final)).take m
      let ys := (flat (obs s₂ final₂)).take n
      (∀ va, (true,va) ∈ xs ↔ (true,va) ∈ ys) →
      xs = ys ∧ (obs s final).take m = (obs s₂ final₂).take n := by
  intro store store₂ project obs flat m n xs ys same
  let R := fun x y : BitVec 64 => 0 < (y - x).toNat ∧ (y - x).toNat ≤ 15
  let addr := fun r : Option Nat × Nat × Bool => project r.1
  let wr := fun va : BitVec 64 => (true,va)
  let unit := fun va : BitVec 64 => (true,va,(1 : Nat))
  have repr (a b : State) (k : Nat)
      (onlyWrites : ∀ r ∈ dataVATraceV3 (eventDelta a b), ∃ va, r = (some va,1,true)) :
      let vs := ((dataVATraceV3 (eventDelta a b)).map addr).take k
      (flat (obs a b)).take k = vs.map wr ∧ (obs a b).take k = vs.map unit := by
    intro vs
    have eq : obs a b = ((dataVATraceV3 (eventDelta a b)).map addr).map unit := by
      unfold obs
      rw [List.map_map]
      apply List.map_congr_left
      intro r hr
      obtain ⟨_,rfl⟩ := onlyWrites r hr
      rfl
    have one (vs : List (BitVec 64)) : flat (vs.map unit) = vs.map wr := by
      induction vs with
      | nil => rfl
      | cons v vs ih =>
        change [(true,v + 0#64)] ++ flat (vs.map unit) = _
        rw [BitVec.add_zero,ih]
        rfl
    rw [eq,one,List.map_take,List.map_take]
    exact ⟨rfl,rfl⟩
  let as₁ := ((dataVATraceV3 (eventDelta s final)).map addr).take m
  let as₂ := ((dataVATraceV3 (eventDelta s₂ final₂)).map addr).take n
  obtain ⟨a,b⟩ := repr s final m (gb10_sve_store_only H matched host wb aligned view p hp hit ok store)
  obtain ⟨c,d⟩ := repr s₂ final₂ n
    (gb10_sve_store_only H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ store₂)
  change xs = as₁.map wr at a
  change ys = as₂.map wr at c
  have left : as₁.Pairwise R := (List.pairwise_map.mpr
    (gb10_sve_trace_distance H matched host wb aligned view p hp hit ok) :
    ((dataVATraceV3 (eventDelta s final)).map addr).Pairwise R).sublist (List.take_sublist ..)
  have right : as₂.Pairwise R := (List.pairwise_map.mpr
    (gb10_sve_trace_distance H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂) :
    ((dataVATraceV3 (eventDelta s₂ final₂)).map addr).Pairwise R).sublist (List.take_sublist ..)
  have ne : ∀ {x y}, R x y → x ≠ y := by
    intro x y h eq
    subst y
    have pos := h.1
    rw [BitVec.sub_self] at pos
    contradiction
  have eq : as₁ = as₂ := by
    refine List.Perm.eq_of_pairwise ?_ left right ?_
    · intro x y _ _ ab ba
      have zero : (y - x) + (x - y) = 0#64 := by
        rw [BitVec.sub_eq_add_neg x y,← BitVec.add_assoc,BitVec.sub_add_cancel,BitVec.add_neg_eq_sub,BitVec.sub_self]
      unfold R at ab ba
      have sum := congrArg BitVec.toNat zero
      rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)] at sum
      change (y - x).toNat + (x - y).toNat = 0 at sum
      omega
    · apply (List.perm_ext_iff_of_nodup (left.imp ne) (right.imp ne)).mpr
      intro va
      simpa [a,c,wr] using same va
  exact ⟨a.trans ((congrArg (List.map wr) eq).trans c.symm),
    b.trans ((congrArg (List.map unit) eq).trans d.symm)⟩

end IsaWitness.Chip.GB10
end
