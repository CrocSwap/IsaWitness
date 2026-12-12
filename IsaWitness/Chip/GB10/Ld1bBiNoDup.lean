/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveUniqueByteRows
public import IsaWitness.Chip.GB10.SveByteNoDup
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Read
public import IsaWitness.Chip.GB10.Ld1bBiEvents
public import IsaWitness.Chip.GB10.SveGb10Length
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false


open SimdLength Forms.Sve Forms.Sve.Bytes Forms.Sve.Ld1bBi
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

open IsaWitness.Std.Leak
theorem gb10_ld1bBi_nodup {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (hit : w &&& ld1bBi.mask = ld1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    let rows := dataVATraceV3 (eventDelta s final)
    rows.Nodup ∧ (rows.map Prod.fst).Nodup ∧
    (∀ va : Nat, (rows.map Prod.fst).count (some va) ≤ 1) ∧
    ∀ row, rows.count row ≤ 1 := by
  obtain ⟨_,_,x,_,ptr,_,trace⟩ :=
    gb10_ld1bBi_events H matched aligned view host wb hit ok user
  let n := Ld1bRegistry.predicateSize (lengthAt s.regs).toNat
  let m := pValue (pg x) n s.regs
  have bound : n ≤ 256 := by unfold n; rw [gb10_sve_length matched]; decide +kernel
  exact sve_unique_byte_rows (addr := fun i : Nat => (address x.imm4.toInt n ptr i).toNat)
    trace (sve_byte_nodup ptr (x.imm4.toInt * n) n (fun i => Mask.active m 8 i) bound)

end IsaWitness.Chip.GB10
end
