/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveRecoverLanes
public import IsaWitness.Chip.GB10.Ld1bBrEvents
public import IsaWitness.Chip.GB10.SveGb10Length
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Encode
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000
open Leak Forms.Sve Forms.Sve.Ld1bBr Forms.Sve.Bytes SimdLength
theorem gb10_ld1bBr_recover_mask {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& ld1bBr.mask = ld1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    let mask := pValue (pg x) 16 s.regs
    let start := Sail.BitVec.addInt (Bytes.base x.rn s.regs) (offset x.rm s.regs).toNat
    let recovered := (dataVATraceV3 (eventDelta s final)).map fun row =>
      (BitVec.ofNat 64 (row.1.getD 0) - start).toNat
    recovered = (List.range' 0 16).filter (fun i : Nat => Mask.active mask 8 i) ∧
      ∀ i : Nat, i ∈ recovered ↔ i < 16 ∧ Mask.active mask 8 i = true := by
  obtain ⟨_,_,y,word,_,tr⟩ := gb10_ld1bBr_events H matched aligned view host wb hit ok user
  cases encode_inj word
  rw [gb10_sve_length matched] at tr
  intro mask start recovered
  have eq : recovered = (List.range' 0 16).filter (fun i : Nat => Mask.active mask 8 i) := by
    refine sve_recover_lanes (Bytes.base x.rn s.regs) (offset x.rm s.regs).toNat
      (wr := false) ?_ tr
    intro i hi
    have lt : i < 16 := by simpa using (List.mem_range'_1.mp (List.mem_filter.mp hi).1).2
    omega
  refine ⟨eq,fun i => ?_⟩
  rw [eq,List.mem_filter,List.mem_range'_1]
  simp

end IsaWitness.Chip.GB10
end
