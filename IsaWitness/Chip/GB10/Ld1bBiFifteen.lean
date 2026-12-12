/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiShortMask
public import IsaWitness.Chip.GB10.Ld1bBiPrefixOrder
public import IsaWitness.Chip.GB10.SveFullMask
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000

open Forms.Sve.Ld1bBi Forms.Sve Forms.Sve.Bytes SimdLength

open Leak
set_option maxHeartbeats 1200000

theorem gb10_ld1bBi_fifteen {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& ld1bBi.mask = ld1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL ≠ EL0)
    (count : (dataVATraceV3 (eventDelta s final)).length = 15) :
    let m := pValue (pg x) 16 s.regs
    let addr := address x.imm4.toInt 16 (Bytes.base x.rn s.regs)
    (∀ i : Nat, i < 16 → Mask.active m 8 i = true) ∧
    dataVATraceV3 (eventDelta s final) =
      (List.range' 0 15).map (fun i : Nat => (some (addr i).toNat,1,false)) := by
  intro m addr
  obtain ⟨done,pre,tr⟩ := gb10_ld1bBi_completed_prefix H matched host wb aligned view hit ok
  have size := count
  rw [tr,List.length_map] at size
  have lower := pre.length_le
  have short := gb10_ld1bBi_short_mask H matched host wb aligned view hit ok user (by omega)
  have upper := List.length_filter_le (fun i : Nat => Mask.active m 8 i) (List.range' 0 16)
  rw [List.length_range'] at upper
  obtain ⟨_,on,allOn⟩ := sve_full_mask (active := fun i : Nat => Mask.active m 8 i)
    (Nat.le_refl 16) (by unfold m at *; omega)
  rw [allOn] at pre
  obtain ⟨tail,cut⟩ := pre
  have prefixEq := congrArg (List.take done.length) cut
  rw [List.take_left,size] at prefixEq
  have eq : done = List.range' 0 15 := prefixEq
  rw [eq] at tr
  exact ⟨on,tr⟩

end IsaWitness.Chip.GB10
end
