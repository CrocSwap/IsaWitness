/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Bytes.Effects
import all IsaWitness.Std.Forms.Sve.Bytes.Effect
import all IsaWitness.Std.Forms.Sve.Bytes.Footprint
public import IsaWitness.Std.Forms.Sve.Length.Defs
public import IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Std.Forms.Sve.Length.Defs
import all IsaWitness.Std.Forms.Sve.Length.Gate
public import IsaWitness.Std.Kit.SveAccess.Control
import all IsaWitness.Std.Kit.UserView.SimdEffectsAuto
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.BtiStep

public section
namespace IsaWitness.Std.Forms.Sve.Bytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

open UserView SimdAccess UserView.SimdEffectsAuto SimdControlFacts
namespace effects

variable {ld : Bool} {ks : List Nat}
set_option maxRecDepth 15000
set_option maxHeartbeats 2500000

private theorem validEnter (s1 : 721 ∈ ks) (s2 : 137 ∈ ks) (s3 : 6 ∈ ks) (kind : Exception) (code : BitVec 25) (target : BitVec 2) :
    effects ld ks (SveAccess.enterTrap kind code target) := by
  unfold SveAccess.enterTrap
  refine choose s1 fun _ => choose s2 fun _ => choose s3 fun _ => ?_
  exact ⟨.call fun _ => .done, .call (by intro; simp [calls, Call.kind, Exc.kind]) fun _ => .done,
    .call fun _ => .done⟩

private theorem validFP (target : BitVec 2) : effects ld ks (fpTrap target) := by
  unfold effects fpTrap
  refine ⟨?_, ?_, ?_⟩ <;> simd_effects_auto <;> simp [calls, Call.kind, Exc.kind]

private theorem validUndef : effects ld ks undefinedBody :=
  ⟨.raise, .raise, .raise⟩


theorem validEod (bti : Bool) {p : Prog} (h : effects ld ks p) : effects ld ks (EodCases.eodW bti p) := by
  cases bti
  · exact h
  · apply closed.test _ h
    exact ⟨.call (fun _ => h.1), .call (by intro; simp [calls, Call.kind, Exc.kind]) (fun _ => h.2.1),
      .call (fun _ => h.2.2)⟩


theorem guarded (s1 : 721 ∈ ks) (s2 : 137 ∈ ks) (s3 : 6 ∈ ks) (bti : Bool) {p : Prog} (h : effects ld ks p) :
    effects ld ks (gate bti (EodCases.eodW bti (SveAccess.checkSVE p))) :=
  closed.test (validEod bti (SveAccess.checkSVE_closed closed (validEnter s1 s2 s3) validFP validUndef h))
    (validEod bti validUndef)

theorem decodePrefix (see : Int) {p : Prog} (h : effects ld ks p) :
    effects ld ks (BtiStep.decodePrefix see [] p) := by
  exact ⟨.setRegs (by
    intro l hl
    simp only [BtiStep.seeFootprint, List.mem_singleton] at hl
    cases ld <;> simp [hl, loadWrites, storeWrites]) h.1, .setRegs h.2.1, .setRegs h.2.2⟩

end effects

end IsaWitness.Std.Forms.Sve.Bytes
end
