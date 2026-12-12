/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFifteenMask
public import IsaWitness.Chip.GB10.St1bBiShortMask
public import IsaWitness.Chip.GB10.St1bBiEqualFault
public import IsaWitness.Chip.GB10.SveStrictPrefix
import IsaWitness.Std.Forms.Sve.St1bBi.Access
public import IsaWitness.Chip.GB10.SveFetchWB
import all IsaWitness.Chip.GB10.SveFetchRegisters
public import IsaWitness.Chip.GB10.SveStageOneEntry
public import IsaWitness.Chip.GB10.SveGb10Length
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Chip.GB10.St1bBiErrorPrefix
public import IsaWitness.Chip.GB10.St1bBiSpEvents
public import IsaWitness.Chip.GB10.SveObservedEvents
public import IsaWitness.Chip.GB10.SveInterruptEvents
public import IsaWitness.Chip.GB10.SveWordIff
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

open Forms.Sve.St1bBi Forms.Sve Forms.Sve.Bytes SimdLength

open Leak
set_option maxHeartbeats 1200000

theorem gb10_st1bBi_fifteen {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& st1bBi.mask = st1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL ≠ EL0)
    (count : (dataVATraceV3 (eventDelta s final)).length = 15) :
    lanes x 128 = 16 ∧
    (∀ i : Nat, i < 16 → Mask.active (pValue (pg x) 16 s.regs) (width x) i = true) ∧
    dataVATraceV3 (eventDelta s final) = (List.range' 0 15).map (fun i : Nat =>
      (some (address x.imm4.toInt 16 (Bytes.base x.rn s.regs) i).toNat,1,true)) := by
  obtain ⟨done,pre,tr⟩ := gb10_st1bBi_completed_prefix H matched host wb aligned view hit ok
  rw [tr,List.length_map] at count
  have short := gb10_st1bBi_short_mask H matched host wb aligned view hit ok user
    (Nat.lt_of_lt_of_le (by omega : 0 < done.length) pre.length_le)
  rw [tr,List.length_map] at short
  have lim := sve_gb10_lanes matched (width_valid x)
  rw [gb10_sve_length matched] at lim
  obtain ⟨size,bits,indices⟩ := sve_fifteen_mask (n := lanes x 128) lim pre count short
  rw [indices,size] at tr
  exact ⟨size,bits,tr⟩

end IsaWitness.Chip.GB10
end
