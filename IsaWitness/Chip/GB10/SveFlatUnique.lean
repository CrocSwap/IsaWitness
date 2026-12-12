/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTraceDistance
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000

open Leak
open scoped List
theorem gb10_sve_flat_unique {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    let rows := dataVATraceV3 (eventDelta s final)
    let accesses := rows.map fun row => (row.2.2,BitVec.ofNat 64 (row.1.getD 0),row.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    (bytes.map Prod.snd).Nodup ∧
      ∀ pre, pre <+: bytes → (pre.map Prod.snd).Nodup ∧
        ∀ va, (pre.map Prod.snd).count va ≤ 1 := by
  intro rows accesses bytes
  obtain ⟨start,wr,span⟩ := gb10_sve_trace_span H matched host wb aligned view p hp hit ok
  have unitSize : ∀ r ∈ rows, r.2.1 = 1 := by
    intro r hr
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp (span.subset hr)
    rfl
  have flat : bytes = rows.map (fun r => (r.2.2,BitVec.ofNat 64 (r.1.getD 0))) := by
    unfold bytes accesses
    clear span
    generalize rows = xs at unitSize ⊢
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      have one := unitSize a List.mem_cons_self
      have tail := ih (fun r hr => unitSize r (List.mem_cons_of_mem _ hr))
      rw [List.map_cons,List.flatMap_cons,one,tail]
      simp [show List.range 1 = [0] by rfl]
  have unique : (bytes.map Prod.snd).Nodup := by
    rw [flat,List.map_map]
    apply List.pairwise_map.mpr
    have dist := gb10_sve_trace_distance H matched host wb aligned view p hp hit ok
    refine dist.imp ?_
    intro a b h eq
    change BitVec.ofNat 64 (a.1.getD 0) = BitVec.ofNat 64 (b.1.getD 0) at eq
    have lt := h.1
    rw [eq,BitVec.sub_self] at lt
    contradiction
  refine ⟨unique,fun pre prefixRows => ?_⟩
  have h := (prefixRows.sublist.map Prod.snd).nodup unique
  exact ⟨h,List.nodup_iff_count.mp h⟩

end IsaWitness.Chip.GB10
end
