/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStorePrefixMem
public import IsaWitness.Chip.GB10.SveFirstSpan
public import IsaWitness.Chip.GB10.SveByteEvents
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000

open Leak
set_option maxHeartbeats 1000000

theorem gb10_sve_commit_span {α : Type} {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (store : p.key = st1bBrKey ∨ p.key = st1bBiKey)
    (old new : BitVec 64 → α) (n : Nat)
    {head : Option Nat × Nat × Bool} {tail : List (Option Nat × Nat × Bool)}
    (eq : dataVATraceV3 (eventDelta s final) = head :: tail) :
    let project := fun v : Option Nat => BitVec.ofNat 64 (v.getD 0)
    let first := project head.1
    let rows := dataVATraceV3 (eventDelta s final)
    let accesses := rows.map fun row => (row.2.2,project row.1,row.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let copy := fun x : BitVec 64 => if (true,x) ∈ bytes.take n then new x else old x
    ∀ va : BitVec 64, 16 ≤ (va - first).toNat → copy va = old va := by
  intro project first rows accesses bytes copy va far
  apply (gb10_sve_store_prefix_mem H matched host wb aligned view p hp hit ok store project old new n va).2.2
  intro mem
  obtain ⟨row,seen,rfl⟩ := List.mem_map.mp mem
  obtain ⟨b,wr,h,span⟩ := gb10_sve_first_span H matched host wb aligned view p hp hit ok eq
  have start : first = b := by unfold first project; rw [h]; simp
  obtain ⟨i,lt,rfl⟩ := span row (List.mem_of_mem_take seen)
  rw [start] at far
  unfold project at far
  simp only [Option.getD,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_comm b,
    BitVec.add_sub_cancel,BitVec.toNat_ofNat] at far
  omega

end IsaWitness.Chip.GB10
end
