/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLoadNextVA
public import IsaWitness.Chip.GB10.SveByteCut
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 15000
open Forms.Sve
theorem gb10_sve_load_cut_absent {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 →
    0 < (dataVATraceV3 (eventDelta s final)).length →
    (p.key = ld1bBrKey ∨ p.key = ld1bBiKey) →
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor),
      Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∧
      let rows := dataVATraceV3 (eventDelta s final)
      let project := fun a : Option Nat => BitVec.ofNat 64 (a.getD 0)
      let accesses := rows.map fun r => (r.2.2,project r.1,r.2.1)
      let bytes := accesses.flatMap fun a =>
        (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
      ∀ k, some va.toNat ∉ (rows.take k).map Prod.fst ∧
        va ∉ (bytes.take k).map Prod.snd ∧
        ∀ r ∈ rows.take k, project r.1 ≠ va := by
  intro above pos load
  obtain ⟨va,u,z,d,call,missing,near⟩ :=
    gb10_sve_load_next_va H matched host wb aligned view p hp hit ok above pos load
  refine ⟨va,u,z,d,call,?_⟩
  intro rows project accesses bytes k
  have diff (r) (h : r ∈ rows.take k) : project r.1 ≠ va := by
    intro eq
    have gap : 0 < (va - project r.1).toNat := (near r (List.mem_of_mem_take h)).1
    rw [eq,BitVec.sub_self] at gap
    contradiction
  refine ⟨?_,?_,diff⟩
  · rw [List.map_take]
    exact fun h => missing (List.mem_of_mem_take h)
  · have flat : bytes = rows.map (fun r => (r.2.2,project r.1)) :=
      (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project
        (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl)
        (fun _ _ _ _ => rfl) k).2.1
    rw [flat,← List.map_take,List.map_map]
    intro h
    obtain ⟨r,hr,e⟩ := List.mem_map.mp h
    exact diff r hr e
end IsaWitness.Chip.GB10
end
