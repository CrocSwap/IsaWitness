/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFirstSpan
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
open scoped List

theorem gb10_sve_load_after_store {real : Type} [SailReal real]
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
    let left := dataVATraceV3 (eventDelta s final)
    let right := dataVATraceV3 (eventDelta s₂ final₂)
    (∀ a b, left.head? = some a → right.head? = some b →
      let x := BitVec.ofNat 64 (a.1.getD 0)
      let y := BitVec.ofNat 64 (b.1.getD 0)
      ∀ i j : Nat, i < 16 → j < 16 → x + BitVec.ofNat 64 i ≠ y + BitVec.ofNat 64 j) →
    let project := fun v : Option Nat => BitVec.ofNat 64 (v.getD 0)
    let bytes := fun rows : List (Option Nat × Nat × Bool) =>
      (rows.map fun row => (row.2.2,project row.1,row.2.1)).flatMap fun a =>
        (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    (∀ va wr dir, (wr,va) ∈ bytes left → (dir,va) ∉ bytes right) ∧
    ∀ {α : Type} (old new : BitVec 64 → α) (n : Nat),
      let after := fun va => if (true,va) ∈ (bytes left).take n then new va else old va
      ∀ va, (false,va) ∈ bytes right → after va = old va := by
  intro left right apart project bytes
  have span {rows : List (Option Nat × Nat × Bool)} {b : BitVec 64} {flag : Bool}
      (all : ∀ row ∈ rows, ∃ i : Nat, i < 16 ∧ row = (some (b + BitVec.ofNat 64 i).toNat,1,flag))
      {va : BitVec 64} {wr : Bool} (mem : (wr,va) ∈ bytes rows) :
      ∃ i : Nat, i < 16 ∧ va = b + BitVec.ofNat 64 i := by
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp mem
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp ha
    obtain ⟨i,lt,rfl⟩ := all row hr
    obtain ⟨j,jmem,eq⟩ := List.mem_map.mp h
    have zero : j = 0 := by have jlt : j < 1 := List.mem_range.mp jmem; omega
    subst j
    refine ⟨i,lt,?_⟩
    have val := (Prod.mk.inj eq).2.symm
    change va = BitVec.ofNat 64 (b + BitVec.ofNat 64 i).toNat + 0#64 at val
    rw [BitVec.add_zero,BitVec.ofNat_toNat,BitVec.setWidth_eq] at val
    exact val
  have safe : ∀ va wr dir, (wr,va) ∈ bytes left → (dir,va) ∉ bytes right := by
    intro va wr dir mem mem₂
    cases l : left with
    | nil => simp [l,bytes] at mem
    | cons a xs =>
      cases r : right with
      | nil => simp [r,bytes] at mem₂
      | cons b ys =>
        obtain ⟨x,f,hx,ax⟩ := gb10_sve_first_span H matched host wb aligned view p hp hit ok l
        obtain ⟨y,g,hy,ay⟩ := gb10_sve_first_span H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ r
        obtain ⟨i,hi,ei⟩ := span ax mem
        obtain ⟨j,hj,ej⟩ := span ay mem₂
        have ne := apart a b (by rw [l]; rfl) (by rw [r]; rfl) i j hi hj
        rw [hx,hy] at ne
        simp only [Option.getD,BitVec.ofNat_toNat,BitVec.setWidth_eq] at ne
        exact ne (ei.symm.trans ej)
  refine ⟨safe,?_⟩
  intro α old new n after va read
  exact ite_eq_right (fun m => safe va true false (List.mem_of_mem_take m) read)

end IsaWitness.Chip.GB10
end
