/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBrInitialEvents
import IsaWitness.Std.Forms.Sve.St1bBr.Access
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.St1bBr.Encode
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Cycle.OutcomeDefs

public section
namespace IsaWitness.Chip.GB10

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

open Forms.Sve Forms.Sve.St1bBr Forms.Sve.Bytes
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

open Leak Leak.Sve
open SimdLength SimdAccess

theorem st1bBr_lanes_bound (x : Fields) (r : Regs) :
    lanes x (lengthAt r).toNat ≤ (lengthAt r).toNat / 8 ∧ (lengthAt r).toNat / 8 ≤ 256 := by
  have valid : ValidImplementedVectorLength (lengthAt r) := roundedLength_valid _ _
  simp [ValidImplementedVectorLength] at valid
  have widths := width_valid x
  simp at widths
  unfold lanes
  rcases widths with hw | hw | hw | hw <;> rw [hw] <;>
    rcases valid with h | h | h | h | h <;> rw [h] <;> decide

theorem gb10_st1bBr_event_bound {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& st1bBr.mask = st1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    let count := (dataVATraceV3 (eventDelta s final)).length
    ∃ x : Fields, encode x = w ∧ count ≤ lanes x (lengthAt s.regs).toNat ∧
      lanes x (lengthAt s.regs).toNat ≤ (lengthAt s.regs).toNat / 8 ∧
      (lengthAt s.regs).toNat / 8 ≤ 256 := by
  obtain ⟨_,_,_,x,eq,_,tr⟩ := gb10_st1bBr_initial_events H matched host wb aligned view hit ok user
  refine ⟨x,eq,?_,st1bBr_lanes_bound x s.regs⟩
  rw [tr,List.length_map]
  exact Nat.le_trans (List.length_filter_le ..) (by simp)

end IsaWitness.Chip.GB10
end
