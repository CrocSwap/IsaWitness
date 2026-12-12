/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStoreIndexExact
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
theorem gb10_sve_store_fault_recover {real : Type} [SailReal real]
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
      (rows.length = 15 → ∀ first tail, rows = first :: tail →
        va = addr first + 15#64 ∧
        ∀ candidate : BitVec 64, (candidate - addr first).toNat = 15 → candidate = va) := by
  intro above pos store rows addr
  obtain ⟨va,u,z,d,byte,call,exactPos⟩ :=
    gb10_sve_store_index_exact H matched host wb aligned view p hp hit ok above pos store
  refine ⟨va,u,z,d,byte,call,?_⟩
  intro full first tail split
  have gap : (va - addr (rows[0]'pos)).toNat = 15 := (exactPos full 0 pos).1
  simp only [split,List.getElem_cons_zero] at gap
  constructor
  · apply BitVec.eq_of_toNat_eq
    have x := va.isLt
    have y := (addr first).isLt
    rw [BitVec.toNat_sub] at gap
    rw [BitVec.toNat_add]
    change va.toNat = ((addr first).toNat + 15) % 2^64
    omega
  · intro candidate h
    exact (BitVec.sub_left_inj (addr first)).mp (BitVec.eq_of_toNat_eq (h.trans gap.symm))

end IsaWitness.Chip.GB10
end
