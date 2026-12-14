/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.Interface.SveV1.R
import IsaWitness.ModelIface.Decode.Groups.SVE

public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Decode.SimdRouting
namespace IsaWitness.ModelIface.Decode.SveV1
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

private def segment : DeltaKey → Nat
  | .whilelo => 4
  | .cntb => 7
  | .dup | .ptrue => 9
  | .ld1bBr => 21
  | .ld1bBi => 22
  | .st1bBr => 26
  | .st1bBi => 27

private theorem certified (k : DeltaKey) :
    certifiedSegment Groups.SVE.catalog (segment k) k.desc.mask k.desc.value
      none k.desc.see [] = true := by
  cases k <;> decide +kernel

/-- All eight source handlers, before field simplification. The certified search skips
earlier segments and binds the exact winning action, including the SEE update. -/
theorem routes (k : DeltaKey) : Routes k := by
  intro w pinned
  constructor
  intro real inst pc s ready
  have below : Register.SEE.get s.regs < k.desc.see := of_decide_eq_true ready
  have top : (__DecodeA64 (real := real) pc w : SailM Unit) =
      __DecodeA64_SVE (real := real) pc w := by
    have z : (w.extractLsb' 25 4 == 0#4) = false :=
      Guard.determine_sound (.slice 25 4 0#4) pinned (by cases k <;> decide +kernel)
    have one : (w.extractLsb' 25 4 == 1#4) = false :=
      Guard.determine_sound (.slice 25 4 1#4) pinned (by cases k <;> decide +kernel)
    have two : (w.extractLsb' 25 4 == 2#4) = true :=
      Guard.determine_sound (.slice 25 4 2#4) pinned (by cases k <;> decide +kernel)
    simp only [__DecodeA64, Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.castWidth_eq,
      Nat.reduceSub, Nat.reduceAdd, z, one, two, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rw [top, Groups.SVE.decodeSegments]
  simp only [Groups.SVE.S00.exactSegment, Groups.SVE.S01.exactSegment,
    Groups.SVE.S02.exactSegment, Groups.SVE.S03.exactSegment, Groups.SVE.S04.exactSegment,
    Groups.SVE.S05.exactSegment, Groups.SVE.S06.exactSegment, Groups.SVE.S07.exactSegment,
    Groups.SVE.S08.exactSegment, Groups.SVE.S09.exactSegment, Groups.SVE.S10.exactSegment,
    Groups.SVE.S11.exactSegment, Groups.SVE.S12.exactSegment, Groups.SVE.S13.exactSegment,
    Groups.SVE.S14.exactSegment, Groups.SVE.S15.exactSegment, Groups.SVE.S16.exactSegment,
    Groups.SVE.S17.exactSegment, Groups.SVE.S18.exactSegment, Groups.SVE.S19.exactSegment,
    Groups.SVE.S20.exactSegment, Groups.SVE.S21.exactSegment, Groups.SVE.S22.exactSegment,
    Groups.SVE.S23.exactSegment, Groups.SVE.S24.exactSegment, Groups.SVE.S25.exactSegment,
    Groups.SVE.S26.exactSegment, Groups.SVE.S27.exactSegment]
  have inside : segment k < (Groups.SVE.blocks (real := real) pc w).length := by
    cases k <;> simp [segment, Groups.SVE.blocks]
  have winner : ∃ guard : Guard,
      (Groups.SVE.blocks (real := real) pc w)[segment k].find?
        (fun row => row.route.see == k.desc.see) =
        some ⟨⟨guard, k.desc.see⟩, handler w k⟩ := by
    cases k <;> exact ⟨_, rfl⟩
  obtain ⟨guard, hit⟩ := winner
  exact findCertifiedSegment (Groups.SVE.blocks (real := real) pc w) (segment k) inside
    (__DecodeA64_SVE__seg28 pc w) s none k.desc.see
    ⟨⟨guard, k.desc.see⟩, handler w k⟩ pinned (fun _ h => by cases h) below
    [] (fun _ h => by cases h) (by rw [Groups.SVE.blocks_routes]; exact certified k) hit

theorem cntb_route : Routes .cntb := routes .cntb

end IsaWitness.ModelIface.Decode.SveV1
