/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.Std.Forms.Sve.St1bBi.Access
public import IsaWitness.Chip.GB10.St1bBiSpEvents
public import IsaWitness.Chip.GB10.SveGb10Length
public import IsaWitness.Chip.GB10.SveRecoverLanes
public import IsaWitness.Chip.GB10.SvePrefixMask
public import IsaWitness.Chip.GB10.St1bBiEqualFault
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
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

open Forms.Sve.St1bBi Forms.Sve Forms.Sve.Bytes SimdLength

open Leak
set_option maxHeartbeats 1200000

theorem gb10_st1bBi_prefix_mask {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& st1bBi.mask = st1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    let n := lanes x 128
    let start := Sail.BitVec.addInt (Bytes.base x.rn s.regs) (x.imm4.toInt * n)
    let m := pValue (pg x) 16 s.regs
    let recovered := (dataVATraceV3 (eventDelta s final)).map fun row =>
      (BitVec.ofNat 64 (row.1.getD 0) - start).toNat
    recovered <+: ((List.range' 0 n).filter fun i : Nat => Mask.active m (width x) i) ∧
    ∀ j ∈ recovered, ∀ i : Nat, i ≤ j → (i ∈ recovered ↔ Mask.active m (width x) i = true) := by
  intro n start m recovered
  obtain ⟨done,pre,tr⟩ := gb10_st1bBi_completed_prefix H matched host wb aligned view hit ok
  have bound : n ≤ 256 := by
    unfold n lanes
    have hw := width_valid x
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with h | h | h | h <;> rw [h] <;> decide
  have eq : recovered = done := by
    refine sve_recover_lanes (Bytes.base x.rn s.regs) (x.imm4.toInt * n) (wr := true) ?_ tr
    intro i hi
    have lt : i < n := by simpa using (List.mem_filter.mp (pre.subset hi)).1
    exact Nat.lt_of_lt_of_le lt bound
  rw [eq]
  exact ⟨pre,fun _ seen _ le => sve_prefix_mask pre seen le⟩

end IsaWitness.Chip.GB10
end
