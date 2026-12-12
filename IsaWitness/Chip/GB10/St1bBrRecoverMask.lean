/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Chip.GB10.SveRecoverLanes
public import IsaWitness.Chip.GB10.St1bBrInitialEvents
public import IsaWitness.Chip.GB10.St1bBrEventBound
public import IsaWitness.Chip.GB10.SveGb10Length
import all IsaWitness.Std.Forms.Sve.St1bBr.Encode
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

theorem gb10_st1bBr_recover_mask {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& st1bBr.mask = st1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0)
    (x : Fields) (encoded : encode x = w) :
    let m := pValue (pg x) 16 s.regs
    let enabled := (List.range' 0 (lanes x 128)).filter fun i : Nat => Mask.active m (width x) i
    let start := Sail.BitVec.addInt (Bytes.base x.rn s.regs) (offset x.rm s.regs).toNat
    let recovered := (dataVATraceV3 (eventDelta s final)).map fun row =>
      (BitVec.ofNat 64 (row.1.getD 0) - start).toNat
    recovered = enabled ∧
      ∀ i : Nat, i ∈ recovered ↔ i < lanes x 128 ∧ Mask.active m (width x) i = true := by
  obtain ⟨_,_,_,x,word,_,tr⟩ := gb10_st1bBr_initial_events H matched host wb aligned view hit ok user
  obtain rfl := encode_inj (word.trans encoded.symm)
  have bound := (st1bBr_lanes_bound x s.regs).1
  rw [gb10_sve_length matched] at bound tr
  intro m enabled start recovered
  have small : ∀ i ∈ enabled, i < 256 := by
    intro i hi
    have lt : i < lanes x 128 := by simpa using (List.mem_filter.mp hi).1
    change lanes x 128 ≤ 16 at bound
    omega
  have inv : recovered = enabled :=
    sve_recover_lanes (Bytes.base x.rn s.regs) (offset x.rm s.regs).toNat small (wr := true) tr
  refine ⟨inv,?_⟩
  rw [inv]
  simp [enabled]

end IsaWitness.Chip.GB10
end
