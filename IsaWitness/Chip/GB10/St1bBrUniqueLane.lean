/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Chip.GB10.St1bBrObservedLane
public import IsaWitness.Chip.GB10.Ld1bBrUniqueLane
public import IsaWitness.Chip.GB10.St1bBrEventBound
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

theorem gb10_st1bBr_unique_lane {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& st1bBr.mask = st1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {row : Option Nat × Nat × Bool}
    (mem : row ∈ dataVATraceV3 (eventDelta s final)) :
    ∃ x : Fields, encode x = w ∧ (x.rm == 31#5) = false ∧
      let vl := (lengthAt s.regs).toNat
      let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
      let addr := address (Bytes.base x.rn s.regs,offset x.rm s.regs)
      ∃ j : Nat, j < lanes x vl ∧ Mask.active m (width x) j = true ∧
        row = (some (addr (Int.ofNat j)).toNat,1,true) ∧
        ∀ k : Nat, k < lanes x vl → row.1 = some (addr (Int.ofNat k)).toNat → k = j := by
  obtain ⟨x,word,valid,j,hj,active,rfl⟩ :=
    gb10_st1bBr_observed_lane H matched host wb aligned view hit ok mem
  refine ⟨x,word,valid,j,hj,active,rfl,?_⟩
  intro k hk eq
  obtain ⟨sz,lim⟩ := st1bBr_lanes_bound x s.regs
  exact sve_byte_lane_injective (Bytes.base x.rn s.regs) (offset x.rm s.regs).toNat
    (i := k) (j := j) (by omega) (by omega) (Option.some.inj eq).symm

end IsaWitness.Chip.GB10
end
