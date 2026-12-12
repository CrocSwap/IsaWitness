/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiEvents
public import IsaWitness.Chip.GB10.Ld1bInactiveMask
public import IsaWitness.Chip.GB10.SveEmptyMask
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
public import IsaWitness.Chip.GB10.SveRecoverLanes
public import IsaWitness.Chip.GB10.SveGb10Length
public import IsaWitness.Chip.GB10.SveFetchWB
public import IsaWitness.Chip.GB10.SveObservedEvents
public import IsaWitness.Chip.GB10.SveInterruptEvents
public import IsaWitness.Chip.GB10.SveWordIff
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false


open SimdLength Forms.Sve Forms.Sve.Ld1bBi Forms.Sve.Bytes
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

open IsaWitness.Std.Leak Ld1bRegistry
theorem gb10_ld1bBi_recover_mask {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (hit : w &&& ld1bBi.mask = ld1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    ∀ x : Fields, encode x = w →
    let n := predicateSize (lengthAt s.regs).toNat
    let m := pValue (pg x) n s.regs
    let start := Sail.BitVec.addInt (Bytes.base x.rn s.regs) (x.imm4.toInt * n)
    let recovered := (dataVATraceV3 (eventDelta s final)).map fun row =>
      (BitVec.ofNat 64 (row.1.getD 0) - start).toNat
    recovered = (List.range' 0 n).filter (fun i : Nat => Mask.active m 8 i) ∧
      ∀ i : Nat, i < n → (i ∈ recovered ↔ Mask.active m 8 i = true) := by
  intro x word n m start recovered
  obtain ⟨_,_,y,enc,ptr,baseEq,events⟩ :=
    gb10_ld1bBi_events H matched aligned view host wb hit ok user
  cases encode_inj (word.trans enc.symm)
  let lanes := (List.range' 0 n).filter (fun i : Nat => Mask.active m 8 i)
  have same : recovered = lanes := by
    apply sve_recover_lanes (Bytes.base x.rn s.regs) (x.imm4.toInt * n) (wr := false)
    · intro i hi
      have lt : i < n := by simpa using (List.mem_filter.mp hi).1
      have small : n ≤ 256 := by unfold n; rw [gb10_sve_length matched]; decide +kernel
      omega
    rw [events]
    apply List.map_congr_left
    intro i hi
    have on : Mask.active m 8 i = true := (List.mem_filter.mp hi).2
    have any : Mask.anyActive m 8 = true := by
      cases h : Mask.anyActive m 8
      · rw [(ld1b_inactive_mask m).mp h,sve_active_zero] at on
        contradiction
      · rfl
    rw [baseEq any]
    rfl
  refine ⟨same,?_⟩
  intro i hi
  rw [same]
  simp [lanes,hi]

end IsaWitness.Chip.GB10
end
