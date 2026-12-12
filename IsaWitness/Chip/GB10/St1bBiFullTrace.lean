/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.St1bBi.Encode
public import IsaWitness.Chip.GB10.SveStrictPrefix
import all IsaWitness.Std.Forms.Sve.St1bBi.Access
public import IsaWitness.Chip.GB10.St1bBiSpEvents
public import IsaWitness.Chip.GB10.SveFullMask
public import IsaWitness.Chip.GB10.St1bBiFaultEvents
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
public import IsaWitness.Chip.GB10.SveGb10Length
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false


open SimdLength Forms.Sve Forms.Sve.St1bBi Forms.Sve.Bytes
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

open IsaWitness.Std.Leak
theorem gb10_st1bBi_full_trace {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (hit : w &&& st1bBi.mask = st1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (full : (dataVATraceV3 (eventDelta s final)).length = 16) :
    final.regs.PSTATE.EL = EL0 ∧ EventsPrefix s final ∧
    ∃ x : Fields, encode x = w ∧ lanes x 128 = 16 ∧
      (∀ i : Nat, i < 16 → Mask.active (pValue (pg x) 16 s.regs) (width x) i = true) ∧
      dataVATraceV3 (eventDelta s final) = (List.range' 0 16).map (fun i : Nat =>
        (some (address x.imm4.toInt 16 (Bytes.base x.rn s.regs) i).toNat,1,true)) := by
  have user : final.regs.PSTATE.EL = EL0 := by
    apply Classical.byContradiction
    intro above
    exact (Nat.ne_of_lt (gb10_st1bBi_fault_events H matched aligned view host wb hit ok above).2.1) full
  obtain ⟨x,word⟩ := encode_onto w hit
  obtain ⟨pre,tr⟩ := gb10_st1bBi_sp_events H matched aligned view hit host wb ok user x word
  have lim := sve_gb10_lanes matched (width_valid x)
  rw [gb10_sve_length matched] at lim
  change lanes x 128 ≤ 16 at lim
  rw [gb10_sve_length matched] at tr
  change dataVATraceV3 (eventDelta s final) = ((List.range' 0 (lanes x 128)).filter fun i : Nat =>
    Mask.active (pValue (pg x) 16 s.regs) (width x) i).map (fun i : Nat =>
    (some (address x.imm4.toInt (lanes x 128) (Bytes.base x.rn s.regs) i).toNat,1,true)) at tr
  rw [tr,List.length_map] at full
  obtain ⟨count,active,allOn⟩ := sve_full_mask lim full
  rw [allOn] at tr
  change lanes x 128 = 16 at count
  rw [count] at tr
  exact ⟨user,pre,x,word,count,active,tr⟩

end IsaWitness.Chip.GB10
end
