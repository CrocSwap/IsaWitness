/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SvePageOrder
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
open Forms.Sve
open scoped List
theorem gb10_sve_span_pages {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {start : BitVec 64} {wr : Bool}
    (first : (dataVATraceV3 (eventDelta s final)).head? = some (some start.toNat,1,wr))
    (far : (some (start + 15#64).toNat,1,wr) ∈ dataVATraceV3 (eventDelta s final))
    (cross : 4080 < start.toNat % 4096) :
    ∃ left right : List (Option Nat × Nat × Bool),
      dataVATraceV3 (eventDelta s final) = left ++ right ∧ left ≠ [] ∧ right ≠ [] ∧
      (∀ row ∈ left, ∃ va : Nat, row = (some va,1,wr) ∧ va / 4096 = start.toNat / 4096) ∧
      (∀ row ∈ right, ∃ va : Nat, row = (some va,1,wr) ∧
        va / 4096 = (start.toNat / 4096 + 1) % 2 ^ 52) := by
  obtain ⟨_,_,page,dir,l,r,_,eq,hl,hr⟩ :=
    gb10_sve_page_order H matched host wb aligned view p hp hit ok
  have different : (start + 15#64).toNat / 4096 ≠ start.toNat / 4096 := by
    have bound := start.isLt
    rw [BitVec.toNat_add,show (15#64).toNat = 15 by decide]
    omega
  have mixed {k : Nat} (uniform : ∀ row ∈ dataVATraceV3 (eventDelta s final),
      ∃ va : Nat, row = (some va,1,dir) ∧ va / 4096 = k) : False := by
    obtain ⟨_,h,ha⟩ := uniform _ (List.mem_of_head? first)
    obtain ⟨_,g,hb⟩ := uniform _ far
    cases h
    cases g
    exact different (hb.trans ha.symm)
  have left : l ≠ [] := by
    rintro rfl
    apply mixed (k := (page + 1) % 2 ^ 52)
    rw [eq]
    exact hr
  have right : r ≠ [] := by
    rintro rfl
    apply mixed (k := page)
    rw [eq,List.append_nil]
    exact hl
  rw [eq,List.head?_append,List.head?_eq_some_head left] at first
  have h : l.head? = some (some start.toNat,1,wr) := by
    rw [List.head?_eq_some_head left]
    exact first
  obtain ⟨_,e,base⟩ := hl _ (List.mem_of_head? h)
  cases e
  subst page
  exact ⟨l,r,eq,left,right,hl,hr⟩

end IsaWitness.Chip.GB10
end
