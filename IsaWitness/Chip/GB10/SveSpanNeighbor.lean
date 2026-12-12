/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFaultRange
public import IsaWitness.Chip.GB10.SveRelativeOrder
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
theorem gb10_sve_span_neighbor {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 →
    ∀ first rest, dataVATraceV3 (eventDelta s final) = first :: rest →
    let addr := fun row : Option Nat × Nat × Bool => BitVec.ofNat 64 (row.1.getD 0)
    ∀ last ∈ first :: rest, (addr last - addr first).toNat = 14 →
    ∃ va : BitVec 64, (∃ front, first :: rest = front ++ [last]) ∧
      va = addr last + 1#64 ∧
      (((first :: rest).map addr) ++ [va]).Pairwise (fun a b =>
        a.toNat < (addr first).toNat → a.toNat < b.toNat ∧ b.toNat < (addr first).toNat) ∧
      ∃ drawn sF sX z u ex d, ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
          ∃ byte, Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z) := by
  intro above first rest eq addr last seen extent
  obtain ⟨va,bound,below,call⟩ :=
    gb10_sve_fault_range H matched host wb aligned view p hp hit ok above first rest eq
  let d := fun a : BitVec 64 => (a - addr first).toNat
  change d va ≤ 15 at bound
  change ∀ row ∈ first :: rest, d (addr row) < d va at below
  change d (addr last) = 14 at extent
  have far := below last seen
  have dist : d va = 15 := by omega
  obtain ⟨pos,incr⟩ := gb10_sve_relative_order H matched host wb aligned view p hp hit ok first rest eq
  have order : ((first :: rest).map addr).Pairwise (fun a b => d a < d b) := by
    rw [List.map_cons,List.pairwise_cons]
    constructor
    · intro x hx
      obtain ⟨row,h,rfl⟩ := List.mem_map.mp hx
      change (addr first - addr first).toNat < _
      rw [BitVec.sub_self]
      exact (pos row h).1
    · apply List.pairwise_map.mpr
      exact List.pairwise_map.mp incr
  refine ⟨va,?_,?_,?_,call⟩
  · obtain ⟨front,tail,h⟩ := List.append_of_mem seen
    refine ⟨front,?_⟩
    rw [h,List.map_append,List.map_cons] at order
    have later := (List.pairwise_cons.mp (List.pairwise_append.mp order).2.1).1
    cases tail with
    | nil => exact h
    | cons x xs =>
      have lt := later (addr x) (by simp)
      have upper := below x (by rw [h]; simp)
      omega
  · have a : va - addr first = 15#64 := BitVec.eq_of_toNat_eq dist
    have b : addr last - addr first = 14#64 := BitVec.eq_of_toNat_eq extent
    have e : va - addr first = (addr last - addr first) + 1#64 := by rw [a,b]; rfl
    calc
      va = (va - addr first) + addr first := (BitVec.sub_add_cancel _ _).symm
      _ = addr last + 1#64 := by
        rw [e,BitVec.add_assoc,BitVec.add_comm (1#64),← BitVec.add_assoc,BitVec.sub_add_cancel]
  · have whole : ((first :: rest).map addr ++ [va]).Pairwise (fun a b => d a < d b) := by
      refine List.pairwise_append.mpr ⟨order,by simp,?_⟩
      intro x hx y hy
      obtain ⟨row,h,rfl⟩ := List.mem_map.mp hx
      rw [List.mem_singleton] at hy
      subst y
      exact below row h
    apply whole.imp
    intro x y lt small
    unfold d at lt
    rw [BitVec.toNat_sub,BitVec.toNat_sub] at lt
    have hx := x.isLt
    have hy := y.isLt
    have hf := (addr first).isLt
    omega

end IsaWitness.Chip.GB10
end
