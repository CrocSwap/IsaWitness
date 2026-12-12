/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStoreNextVA
public import IsaWitness.Chip.GB10.SveStorePrefixMem
public import IsaWitness.Chip.GB10.SveTraceDistance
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
theorem gb10_sve_mixed_sequence_endpoint {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 → 0 < (dataVATraceV3 (eventDelta s final)).length →
    (p.key = st1bBrKey ∨ p.key = st1bBiKey) →
    let rows := dataVATraceV3 (eventDelta s final)
    let addr := fun r : Option Nat × Nat × Bool => BitVec.ofNat 64 (r.1.getD 0)
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor) (byte : BitVec 8),
      Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z ∧
      ∀ (α : Type) (old : BitVec 64 → α) (steps : List (Nat × (BitVec 64 → α))),
        let accesses := rows.map fun q => (q.2.2,addr q,q.2.1)
        let bytes := accesses.flatMap fun a =>
          (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
        let copy := fun (mem : BitVec 64 → α) (op : Nat × (BitVec 64 → α)) (x : BitVec 64) =>
          if (true,x) ∈ bytes.take op.1 then op.2 x else mem x
        steps.Pairwise (fun a b => b.1 < a.1) →
        ∀ a ∈ steps, 0 < a.1 → ∀ i (hi : i < rows.length), i + 1 = a.1 →
          steps.foldl copy old (addr rows[i]) = a.2 (addr rows[i]) := by
  intro above pos isStore rows addr
  obtain ⟨va,u,z,d,byte,call,_,_⟩ :=
    gb10_sve_store_next_va H matched host wb aligned view p hp hit ok above pos isStore
  refine ⟨va,u,z,d,byte,call,?_⟩
  intro α old steps accesses bytes copy order a mem _ i hi last
  obtain ⟨pre,tail,rfl⟩ := List.append_of_mem mem
  have desc := (List.pairwise_cons.mp (List.pairwise_append.mp order).2.1).1
  have trace : rows.Pairwise (fun x y =>
      0 < (addr y - addr x).toNat ∧ (addr y - addr x).toNat ≤ 15) :=
    gb10_sve_trace_distance H matched host wb aligned view p hp hit ok
  have absent : addr rows[i] ∉ (rows.take i).map addr := by
    intro h
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp h
    have split := trace.sublist (List.take_sublist (i+1) rows)
    rw [List.take_succ_eq_append_getElem hi] at split
    have lt := ((List.pairwise_append.mp split).2.2 r hr rows[i] List.mem_cons_self).1
    rw [eq,BitVec.sub_self] at lt
    contradiction
  have stable (l : List (Nat × (BitVec 64 → α))) (base : BitVec 64 → α)
      (lt : ∀ b ∈ l, b.1 < a.1) : l.foldl copy base (addr rows[i]) = base (addr rows[i]) := by
    induction l generalizing base with
    | nil => rfl
    | cons b rest ih =>
      refine (ih (copy base b) (fun c hc => lt c (List.mem_cons_of_mem _ hc))).trans ?_
      apply (gb10_sve_store_prefix_mem H matched host wb aligned view p hp hit ok isStore
        (fun k => BitVec.ofNat 64 (k.getD 0)) base b.2 b.1 (addr rows[i])).2.2
      have le : b.1 ≤ i := by have := lt b List.mem_cons_self; omega
      have sub : (rows.take b.1).Sublist (rows.take i) := by
        rw [← show (rows.take i).take b.1 = rows.take b.1 by rw [List.take_take,Nat.min_eq_left le]]
        exact List.take_sublist ..
      exact fun h => absent ((sub.map addr).subset h)
  rw [List.foldl_append,List.foldl_cons,stable tail _ desc]
  apply (gb10_sve_store_prefix_mem H matched host wb aligned view p hp hit ok isStore
    (fun k => BitVec.ofNat 64 (k.getD 0)) (pre.foldl copy old) a.2 a.1 (addr rows[i])).2.1
  refine List.mem_map.mpr ⟨rows[i],?_,rfl⟩
  rw [← last,List.take_succ_eq_append_getElem hi]
  exact List.mem_append_right _ List.mem_cons_self

end IsaWitness.Chip.GB10
end
