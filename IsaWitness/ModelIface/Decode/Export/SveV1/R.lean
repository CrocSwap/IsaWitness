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

private theorem cntb_cert :
    certifiedSegment Groups.SVE.catalog 7 0xfff0fc00#32 0x0420e000#32 none 1346 [] = true := by
  decide +kernel

/-- All CNTB field values, at any PC and any SEE below the selected branch. -/
theorem cntb_route : Routes .cntb := by
  intro w pinned
  change w &&& 0xfff0fc00#32 = 0x0420e000#32 at pinned
  constructor
  intro real inst pc s ready
  change (Register.SEE.get s.regs <b 1346) = true at ready
  have below : Register.SEE.get s.regs < 1346 := of_decide_eq_true ready
  have top : (__DecodeA64 (real := real) pc w : SailM Unit) =
      __DecodeA64_SVE (real := real) pc w := by
    have z : (w.extractLsb' 25 4 == 0#4) = false :=
      Guard.determine_sound (.slice 25 4 0#4) pinned (by decide +kernel)
    have one : (w.extractLsb' 25 4 == 1#4) = false :=
      Guard.determine_sound (.slice 25 4 1#4) pinned (by decide +kernel)
    have two : (w.extractLsb' 25 4 == 2#4) = true :=
      Guard.determine_sound (.slice 25 4 2#4) pinned (by decide +kernel)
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
  let arm : Arm :=
    ⟨⟨.both (.slice 20 12 66#12) (.slice 10 6 56#6), 1346⟩,
      decode_CNTB_R_S__ (fld w 22 2) (fld w 16 4) (fld w 5 5) (fld w 0 5)⟩
  have hseg :
      runSegments (__DecodeA64_SVE__seg28 pc w)
        ((Groups.SVE.blocks (real := real) pc w).map (runSegment w)) s =
        arm.execute { s with regs := Register.SEE.set arm.route.see s.regs } :=
    findCertifiedSegment (Groups.SVE.blocks (real := real) pc w) 7 (by simp [Groups.SVE.blocks])
      (__DecodeA64_SVE__seg28 pc w) s none 1346 arm pinned (fun _ h => by cases h) below
      [] (fun _ h => by cases h)
      (by rw [Groups.SVE.blocks_routes]; exact cntb_cert)
      (by rfl)
  change runSegments (__DecodeA64_SVE__seg28 pc w)
    ((Groups.SVE.blocks (real := real) pc w).map (runSegment w)) s = _
  exact hseg

end IsaWitness.ModelIface.Decode.SveV1
