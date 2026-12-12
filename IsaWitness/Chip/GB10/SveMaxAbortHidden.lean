/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMaxAbortCut
public import IsaWitness.Chip.GB10.SveFifteenFault
public import IsaWitness.Chip.GB10.SveStoreNoRead
public import IsaWitness.Chip.GB10.SveFlatUnique
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
theorem gb10_sve_max_abort_hidden {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    let project := fun a : Option Nat => BitVec.ofNat 64 (a.getD 0)
    let accesses := (dataVATraceV3 (eventDelta s final)).map fun row =>
      (row.2.2,project row.1,row.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let commit := fun (before newMem : BitVec 64 → BitVec 8) (n : Nat) (va : BitVec 64) =>
      if (true,va) ∈ bytes.take n then newMem va else before va
    ∀ before newMem k (changed : List (BitVec 64)), final.regs.PSTATE.EL ≠ EL0 → k < bytes.length →
      changed.Nodup → changed.length = 14 →
      (∀ va ∈ changed, commit before newMem k va ≠ before va) →
      ∃ start : BitVec 64,
        (dataVATraceV3 (eventDelta s final)).head? = some (some start.toNat,1,true) ∧
        k = 14 ∧ bytes = bytes.take k ++ [(true,start + 14#64)] ∧
        start + 14#64 ∉ (bytes.take k).map Prod.snd ∧
        commit before newMem k (start + 14#64) = before (start + 14#64) := by
  intro project accesses bytes commit before newMem k changed above strict unique size diff
  obtain ⟨rfl,_,len,store⟩ := gb10_sve_max_abort_cut H matched host wb aligned view p hp hit ok
    project before newMem k changed above strict unique size diff
  obtain ⟨start,wr,trace⟩ := gb10_sve_fifteen_fault H matched host wb aligned view p hp hit ok above len
  have head : (dataVATraceV3 (eventDelta s final)).head? = some (some start.toNat,1,wr) := by
    rw [trace,List.range'_succ,List.map_cons,List.head?_cons]
    simp
  obtain ⟨_,e⟩ := gb10_sve_store_only H matched host wb aligned view p hp hit ok store _
    (List.mem_of_head? head)
  cases e
  have flat : bytes = (dataVATraceV3 (eventDelta s final)).map (fun row => (row.2.2,project row.1)) :=
    (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project
      (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) 14).2.1
  have split : bytes = bytes.take 14 ++ [(true,start + 14#64)] := by
    rw [flat,trace,List.map_map,List.range'_1_concat (n := 14),List.map_append]
    rw [List.take_left' (by rw [List.length_map,List.length_range'])]
    rw [List.append_cancel_left_eq]
    change [(true, BitVec.ofNat 64 (start + 14#64).toNat)] = _
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have nodup : (bytes.map Prod.snd).Nodup :=
    (gb10_sve_flat_unique H matched host wb aligned view p hp hit ok).1
  rw [split,List.map_append] at nodup
  have absent : start + 14#64 ∉ (bytes.take 14).map Prod.snd := by
    intro mem
    exact (List.pairwise_append.mp nodup).2.2 _ mem _ List.mem_cons_self rfl
  refine ⟨start,head,rfl,split,absent,?_⟩
  apply ite_eq_right
  exact fun h => absent (List.mem_map.mpr ⟨_,h,rfl⟩)

end IsaWitness.Chip.GB10
end
