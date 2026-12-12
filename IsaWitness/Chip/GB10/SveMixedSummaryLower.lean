/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStoreNextVA
public import IsaWitness.Chip.GB10.SveStorePrefixMem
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
theorem gb10_sve_mixed_summary_lower {real : Type} [SailReal real]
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
      ∀ base : BitVec 64 → BitVec 8,
        let accesses := rows.map fun q => (q.2.2,addr q,q.2.1)
        let bytes := accesses.flatMap fun a =>
          (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
        let copy := fun (mem : BitVec 64 → BitVec 8) (op : Nat × (BitVec 64 → BitVec 8)) (x : BitVec 64) =>
          if (true,x) ∈ bytes.take op.1 then op.2 x else mem x
        ∃ left right : List (Nat × (BitVec 64 → BitVec 8)),
          left.foldl copy base = right.foldl copy base ∧
          ∃ other : BitVec 64 → BitVec 8, ∃ r ∈ rows, left.foldl copy other (addr r) ≠ right.foldl copy other (addr r) := by
  intro above pos isStore rows addr
  obtain ⟨va,u,z,d,byte,call,_,_⟩ :=
    gb10_sve_store_next_va H matched host wb aligned view p hp hit ok above pos isStore
  refine ⟨va,u,z,d,byte,call,?_⟩
  intro base accesses bytes copy
  have h : 0 < rows.length := pos
  let x := addr rows[0]
  let other := fun y => if base y = 0#8 then 1#8 else 0#8
  refine ⟨[],[(1,base)],?_,other,rows[0],List.getElem_mem ..,?_⟩
  · funext q
    change base q = copy base (1,base) q
    simp [copy]
  · have touched : x ∈ (rows.take 1).map addr :=
      List.mem_map.mpr ⟨rows[0],by rw [List.take_succ_eq_append_getElem h]; simp,rfl⟩
    have value : copy other (1,base) x = base x :=
      (gb10_sve_store_prefix_mem H matched host wb aligned view p hp hit ok isStore
        (fun a => BitVec.ofNat 64 (a.getD 0)) other base 1 x).2.1 touched
    change other x ≠ copy other (1,base) x
    rw [value]
    by_cases eq : base x = 0#8
    · simp [other,eq]
    · simp only [other,ite_eq_right eq]; exact Ne.symm eq

end IsaWitness.Chip.GB10
end
