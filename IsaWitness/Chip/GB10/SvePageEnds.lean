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
theorem gb10_sve_page_ends {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {a b : Nat} {r t : Bool}
    (first : (dataVATraceV3 (eventDelta s final)).head? = some (some a,1,r))
    (last : (dataVATraceV3 (eventDelta s final)).getLast? = some (some b,1,t)) :
    (∃ va n dir, (some va,n,dir) ∈ dataVATraceV3 (eventDelta s final) ∧
      va / 4096 ≠ a / 4096) ↔ b / 4096 ≠ a / 4096 := by
  refine ⟨?_,fun cross => ⟨b,1,t,List.mem_of_getLast? last,cross⟩⟩
  obtain ⟨_,_,page,wr,left,right,_,eq,l,rgt⟩ :=
    gb10_sve_page_order H matched host wb aligned view p hp hit ok
  rw [eq] at first last ⊢
  rintro ⟨va,n,dir,seen,cross⟩ same
  have uniform {xs : List (Option Nat × Nat × Bool)} {k : Nat}
      (rows : ∀ row ∈ xs, ∃ v : Nat, row = (some v,1,wr) ∧ v / 4096 = k)
      {u v : Nat} {m p : Nat} {d e : Bool}
      (hu : (some u,m,d) ∈ xs) (hv : (some v,p,e) ∈ xs) : u / 4096 = v / 4096 := by
    obtain ⟨_,h,ha⟩ := rows _ hu
    obtain ⟨_,g,hb⟩ := rows _ hv
    cases h
    cases g
    exact ha.trans hb.symm
  apply cross
  rcases List.mem_append.mp seen with hl | hr
  · have ne := List.ne_nil_of_mem hl
    rw [List.head?_append,List.head?_eq_some_head ne] at first
    exact uniform l hl (List.mem_of_head? (by rw [List.head?_eq_some_head ne]; exact first))
  · have ne := List.ne_nil_of_mem hr
    rw [List.getLast?_append,List.getLast?_eq_some_getLast ne] at last
    have hb := List.mem_of_getLast? (show right.getLast? = some (some b,1,t) by
      rw [List.getLast?_eq_some_getLast ne]; exact last)
    exact (uniform rgt hr hb).trans same

end IsaWitness.Chip.GB10
end
