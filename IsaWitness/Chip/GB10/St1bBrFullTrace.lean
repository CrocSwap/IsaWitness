/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Chip.GB10.St1bBrInitialEvents
public import IsaWitness.Chip.GB10.St1bBrStrictFault
public import IsaWitness.Chip.GB10.St1bBrEventBound
public import IsaWitness.Chip.GB10.SveFullMask
public import IsaWitness.Chip.GB10.SveGb10Length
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

theorem gb10_st1bBr_full_trace {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& st1bBr.mask = st1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (full : (dataVATraceV3 (eventDelta s final)).length = 16) :
    final.regs.PSTATE.EL = EL0 ∧
    ∃ x : Fields, encode x = w ∧ (x.rm == 31#5) = false ∧
      let m := pValue (pg x) 16 s.regs
      let addr := address (Bytes.base x.rn s.regs,offset x.rm s.regs)
      lanes x 128 = 16 ∧ (∀ i : Nat, i < 16 → Mask.active m (width x) i = true) ∧
      dataVATraceV3 (eventDelta s final) =
        (List.range' 0 16).map (fun i : Nat => (some (addr (Int.ofNat i)).toNat,1,true)) := by
  have user : final.regs.PSTATE.EL = EL0 := by
    apply Classical.byContradiction
    intro above
    have lt := gb10_st1bBr_strict_fault H matched host wb aligned view hit ok above
    omega
  obtain ⟨_,_,_,x,word,valid,tr⟩ := gb10_st1bBr_initial_events H matched host wb aligned view hit ok user
  have bound := (st1bBr_lanes_bound x s.regs).1
  rw [gb10_sve_length matched] at bound tr
  rw [tr,List.length_map] at full
  obtain ⟨n,active,order⟩ := sve_full_mask bound full
  dsimp only at tr
  rw [order] at tr
  exact ⟨user,x,word,valid,n,active,tr⟩

end IsaWitness.Chip.GB10
end
