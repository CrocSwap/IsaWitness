/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveRecoverLanes
public import IsaWitness.Chip.GB10.Ld1bBiPrefixOrder
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
public import IsaWitness.Chip.GB10.SvePrefixMask
import all IsaWitness.Std.Kit.SimdLengthQuery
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
theorem gb10_ld1bBi_prefix_mask {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& ld1bBi.mask = ld1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    : let mask := pValue (pg x) 16 s.regs
      let start := Sail.BitVec.addInt (Bytes.base x.rn s.regs) (x.imm4.toInt * 16)
      let recovered := (dataVATraceV3 (eventDelta s final)).map fun row =>
        (BitVec.ofNat 64 (row.1.getD 0) - start).toNat
      recovered <+: ((List.range' 0 16).filter fun i : Nat => Mask.active mask 8 i) ∧
      ∀ j ∈ recovered, j < 16 ∧ ∀ i : Nat, i ≤ j → (i ∈ recovered ↔ Mask.active mask 8 i = true) := by
  intro mask start recovered
  obtain ⟨done,cut,rows⟩ := gb10_ld1bBi_completed_prefix H matched host wb aligned view hit ok
  have bound (j : Nat) (hj : j ∈ done) : j < 16 := by
    simpa using (List.mem_range'_1.mp (List.mem_filter.mp (cut.subset hj)).1).2
  have eq : recovered = done :=
    sve_recover_lanes (Bytes.base x.rn s.regs) (x.imm4.toInt * 16)
      (wr := false) (done := done) (fun i hi => Nat.lt_trans (bound i hi) (by decide)) rows
  rw [eq]
  refine ⟨cut,fun j hj => ⟨bound j hj,?_⟩⟩
  exact fun _ le => sve_prefix_mask cut hj le

end IsaWitness.Chip.GB10
end
