/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Ld1bBr.Encode
public import IsaWitness.Chip.GB10.SveStrictPrefix
public import IsaWitness.Chip.GB10.Ld1bBrEvents
public import IsaWitness.Chip.GB10.SveFullMask
public import IsaWitness.Chip.GB10.Ld1bBrFaultEvents
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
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


open SimdLength Forms.Sve Forms.Sve.Ld1bBr Forms.Sve.Bytes
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

open IsaWitness.Std.Leak
theorem gb10_ld1bBr_full_trace {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (hit : w &&& ld1bBr.mask = ld1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (full : (dataVATraceV3 (eventDelta s final)).length = 16) :
    final.regs.PSTATE.EL = EL0 ∧ EventsPrefix s final ∧
    ∃ x : Fields, encode x = w ∧ (x.rm == 31#5) = false ∧
      (∀ i : Nat, i < 16 → Mask.active (pValue (pg x) 16 s.regs) 8 i = true) ∧
      dataVATraceV3 (eventDelta s final) = (List.range' 0 16).map (fun i : Nat =>
        (some (address (Bytes.base x.rn s.regs,offset x.rm s.regs) i).toNat,1,false)) := by
  have user : final.regs.PSTATE.EL = EL0 := by
    apply Classical.byContradiction
    intro above
    exact (Nat.ne_of_lt (gb10_ld1bBr_fault_events H matched aligned view host wb hit ok above).2.1) full
  obtain ⟨_,pre,x,word,valid,tr⟩ := gb10_ld1bBr_events H matched aligned view host wb hit ok user
  rw [gb10_sve_length matched] at tr
  change dataVATraceV3 (eventDelta s final) = ((List.range' 0 16).filter fun i : Nat =>
    Mask.active (pValue (pg x) 16 s.regs) 8 i).map (fun i : Nat =>
    (some (address (Bytes.base x.rn s.regs,offset x.rm s.regs) i).toNat,1,false)) at tr
  rw [tr,List.length_map] at full
  obtain ⟨count,active,allOn⟩ := sve_full_mask (by decide +kernel : (16 : Nat) ≤ 16) full
  rw [allOn] at tr
  exact ⟨user,pre,x,word,valid,active,tr⟩

end IsaWitness.Chip.GB10
end
