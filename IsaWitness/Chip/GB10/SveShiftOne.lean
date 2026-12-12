/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveCycleUnique
public import IsaWitness.Chip.GB10.SveFullStart
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
theorem gb10_sve_shift_one {real : Type} [SailReal real]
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
    let xs := dataVATraceV3 (eventDelta s final)
    let ys := dataVATraceV3 (eventDelta s₂ final₂)
    xs.length = 16 → ys.length = 16 →
    ∀ (start : BitVec 64) (wr wr₂ : Bool),
      xs.head? = some (some start.toNat,1,wr) →
      ys.head? = some (some (start + 1#64).toNat,1,wr₂) →
      ∃ shared : List (Option Nat), shared.length = 15 ∧ shared.Nodup ∧
        xs.map Prod.fst = some start.toNat :: shared ∧
        ys.map Prod.fst = shared ++ [some (start + 16#64).toNat] ∧
        ∀ va, va ∈ shared ↔ va ∈ xs.map Prod.fst ∧ va ∈ ys.map Prod.fst := by
  intro xs ys full full₂ start wr wr₂ hx hy
  obtain ⟨a,b,_,left,uniq⟩ := gb10_sve_full_start H matched host wb aligned view p hp hit ok full
  obtain ⟨c,d,_,right,uniq₂⟩ := gb10_sve_full_start H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ full₂
  rw [← (uniq start wr hx).1] at left
  rw [← (uniq₂ _ _ hy).1] at right
  let shared := (List.range' 0 15).map fun i : Nat =>
    some (start + 1#64 + BitVec.ofInt 64 i).toNat
  have l : xs.map Prod.fst = some start.toNat :: shared := by
    unfold xs
    rw [left,List.map_map,show List.range' 0 16 = 0 :: (List.range' 0 15).map (· + 1) by rfl,
      List.map_cons,List.map_map]
    change some (start + 0#64).toNat :: _ = _
    rw [BitVec.add_zero]
    congr 1
    apply List.map_congr_left
    intro i _
    change some (start + BitVec.ofInt 64 ((i+1 : Nat) : Int)).toNat = _
    rw [Int.natCast_add,BitVec.ofInt_add,BitVec.add_comm (BitVec.ofInt 64 (i : Int)),← BitVec.add_assoc]
    rfl
  have r : ys.map Prod.fst = shared ++ [some (start + 16#64).toNat] := by
    unfold ys
    rw [right,List.map_map,show List.range' 0 16 = List.range' 0 15 ++ [15] by rfl,
      List.map_append,List.map_cons,List.map_nil]
    have last : start + 1#64 + 15#64 = start + 16#64 := by rw [BitVec.add_assoc]; rfl
    exact congrArg (fun v : BitVec 64 => shared ++ [some v.toNat]) last
  have nd : (xs.map Prod.fst).Nodup :=
    (gb10_sve_cycle_unique H matched host wb aligned view p hp hit ok).2.1
  rw [l,List.nodup_cons] at nd
  refine ⟨shared,by simp [shared],nd.2,l,r,?_⟩
  intro va
  rw [l,r,List.mem_cons,List.mem_append,List.mem_singleton]
  have different : some start.toNat ≠ some (start + 16#64).toNat := by
    intro e
    have h := Option.some.inj e
    rw [BitVec.toNat_add] at h
    have size := start.isLt
    simp only [BitVec.toNat_ofNat] at h
    omega
  exact ⟨fun h => ⟨.inr h,.inl h⟩,fun ⟨x,y⟩ =>
    x.elim (fun e => y.resolve_right (fun f => different (e.symm.trans f))) id⟩

end IsaWitness.Chip.GB10
end
