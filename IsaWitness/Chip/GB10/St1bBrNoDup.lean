/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBrInitialEvents
public import IsaWitness.Chip.GB10.SveByteNoDup
public import IsaWitness.Chip.GB10.SveUniqueByteRows
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import IsaWitness.Std.Forms.Sve.St1bBr.Access
public import IsaWitness.Chip.GB10.SveGb10Length
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false


open SimdLength Forms.Sve Forms.Sve.St1bBr Forms.Sve.Bytes
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

open IsaWitness.Std.Leak
theorem gb10_st1bBr_nodup {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (hit : w &&& st1bBr.mask = st1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    let rows := dataVATraceV3 (eventDelta s final)
    rows.Nodup ∧ (rows.map Prod.fst).Nodup ∧
      (∀ va : Nat, (rows.map Prod.fst).count (some va) ≤ 1) ∧
      ∀ row, rows.count row ≤ 1 := by
  obtain ⟨_,_,_,x,_,_,trace⟩ := gb10_st1bBr_initial_events H matched host wb aligned view hit ok user
  let n := lanes x (lengthAt s.regs).toNat
  have bound : n ≤ 256 := by
    unfold n lanes
    rw [gb10_sve_length matched]
    have hw := width_valid x
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with h | h | h | h <;> rw [h] <;> decide
  let addr : Nat → Nat := fun i => (address (Bytes.base x.rn s.regs,offset x.rm s.regs) i).toNat
  apply sve_unique_byte_rows (addr := addr) trace
  exact sve_byte_nodup (Bytes.base x.rn s.regs) (offset x.rm s.regs).toNat n _ bound

end IsaWitness.Chip.GB10
end
