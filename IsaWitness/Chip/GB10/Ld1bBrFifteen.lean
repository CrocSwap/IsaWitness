/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBrShortMask
public import IsaWitness.Chip.GB10.Ld1bBrMaskBound
public import IsaWitness.Chip.GB10.SveFullMask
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
theorem gb10_ld1bBr_fifteen {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (hit : w &&& ld1bBr.mask = ld1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (above : final.regs.PSTATE.EL ≠ EL0)
    (x : Fields) (encoded : encode x = w)
    (count : (dataVATraceV3 (eventDelta s final)).length = 15) :
    let mask := pValue (pg x) 16 s.regs
    let a := (Bytes.base x.rn s.regs,offset x.rm s.regs)
    (∀ i : Nat, i < 16 → Mask.active mask 8 i = true) ∧
      dataVATraceV3 (eventDelta s final) = (List.range' 0 15).map
        (fun i : Nat => (some (address a i).toNat,1,false)) := by
  have short := gb10_ld1bBr_short_mask H matched aligned view host wb hit ok above x encoded
  obtain ⟨bound,tr⟩ := gb10_ld1bBr_mask_bound H matched aligned view host wb hit ok x encoded
  rw [gb10_sve_length matched,count] at short bound tr
  intro mask a
  let active := fun i : Nat => Mask.active mask 8 i
  have lo : 15 ≤ ((List.range' 0 16).filter active).length := bound
  have lt : 15 < ((List.range' 0 16).filter active).length := short (Nat.lt_of_lt_of_le (by decide : 0 < 15) lo)
  have hi := List.length_filter_le active (List.range' 0 16)
  rw [List.length_range'] at hi
  obtain ⟨_,allOn,full⟩ := sve_full_mask (n := 16) (active := active) (by decide) (by omega)
  refine ⟨allOn,?_⟩
  change dataVATraceV3 (eventDelta s final) =
    (((List.range' 0 16).filter active).take 15).map
      (fun i : Nat => (some (address a i).toNat,1,false)) at tr
  rw [full] at tr
  exact tr

end IsaWitness.Chip.GB10
end
