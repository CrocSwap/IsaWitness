/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiEqualFault
public import IsaWitness.Chip.GB10.Ld1bBiEvents
public import IsaWitness.Chip.GB10.SveGb10Length
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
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

open Forms.Sve.Ld1bBi Forms.Sve Forms.Sve.Bytes SimdLength

open Leak
set_option maxHeartbeats 1200000

theorem gb10_ld1bBi_mask_bound {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& ld1bBi.mask = ld1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
 :
    (dataVATraceV3 (eventDelta s final)).length ≤
      ((List.range' 0 16).filter fun i : Nat => Mask.active (pValue (pg x) 16 s.regs) 8 i).length := by
  by_cases user : final.regs.PSTATE.EL = EL0
  · obtain ⟨_,_,y,word,ptr,_,trace⟩ := gb10_ld1bBi_events H matched aligned view host wb hit ok user
    obtain rfl := encode_inj word
    rw [gb10_sve_length matched] at trace
    rw [trace,List.length_map]
    exact Nat.le_refl _
  obtain ⟨done,pre,tr,_⟩ := gb10_ld1bBi_equal_fault H matched host wb aligned view hit ok user
    H matched host wb aligned view ok user (fun _ => rfl) rfl
  rw [tr,List.length_map]
  exact pre.length_le

end IsaWitness.Chip.GB10
end
