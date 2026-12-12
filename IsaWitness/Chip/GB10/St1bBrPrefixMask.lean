/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Chip.GB10.SveRecoverLanes
public import IsaWitness.Chip.GB10.St1bBrMaskBound
public import IsaWitness.Chip.GB10.St1bBrEventBound
public import IsaWitness.Chip.GB10.SveGb10Length
public import IsaWitness.Chip.GB10.SvePrefixMask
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

open Forms.Sve.St1bBr Forms.Sve Forms.Sve.Bytes SimdLength

open Leak
set_option maxHeartbeats 1200000

theorem gb10_st1bBr_prefix_mask {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& st1bBr.mask = st1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (x : Fields) (encoded : encode x = w) :
    let m := pValue (pg x) 16 s.regs
    let enabled := (List.range' 0 (lanes x 128)).filter fun i : Nat => Mask.active m (width x) i
    let start := Sail.BitVec.addInt (Bytes.base x.rn s.regs) (offset x.rm s.regs).toNat
    let recovered := (dataVATraceV3 (eventDelta s final)).map fun row =>
      (BitVec.ofNat 64 (row.1.getD 0) - start).toNat
    recovered = enabled.take (dataVATraceV3 (eventDelta s final)).length ∧
      ∀ j ∈ recovered, j < lanes x 128 ∧
        ∀ i : Nat, i ≤ j → (i ∈ recovered ↔ Mask.active m (width x) i = true) := by
  intro m enabled start recovered
  have bound := (st1bBr_lanes_bound x s.regs).1
  rw [gb10_sve_length matched] at bound
  change lanes x 128 ≤ 16 at bound
  have tr := (gb10_st1bBr_mask_bound H matched host wb aligned view hit ok x encoded).2
  have pre := List.take_prefix (dataVATraceV3 (eventDelta s final)).length enabled
  have small : ∀ i ∈ enabled.take (dataVATraceV3 (eventDelta s final)).length, i < lanes x 128 := by
    intro i hi
    simpa using (List.mem_filter.mp (pre.subset hi)).1
  have inv : recovered = enabled.take (dataVATraceV3 (eventDelta s final)).length :=
    sve_recover_lanes (Bytes.base x.rn s.regs) (offset x.rm s.regs).toNat
      (wr := true) (fun i hi => Nat.lt_of_lt_of_le (small i hi) (by omega)) tr
  refine ⟨inv,?_⟩
  rw [inv]
  exact fun j hj => ⟨small j hj,fun _ hi => sve_prefix_mask pre hj hi⟩

end IsaWitness.Chip.GB10
end
