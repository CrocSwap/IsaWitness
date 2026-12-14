/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.Groups.BranchExcSys.Whole
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# Certified decode routing for the 11 `MissingSys` System forms (D909)

Reduces `__DecodeA64` to the exact `decode_<form>` action for all 11 forms in
`Forms.System.Missing11` (`dcps1/2/3`, `wfet`, `wfit`, `sys`, `sysl`, `sysp`, `mrs`,
`msr_reg`, `msr_imm`) via `BranchExcSys.Whole.exactSegment` and `SimdRouting.findCertifiedSegment`.
-/

@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.Groups.BranchExcSys
set_option autoImplicit false
set_option maxRecDepth 8192

namespace IsaWitness.ModelIface.Decode.MissingSys

/-- Top-level dispatch from `__DecodeA64` to `__DecodeA64_BranchExcSys` for `0xD4..`/`0xD5..`. -/
theorem decodeTop_branchExcSys {real : Type} [Sail.SailReal real] (pc : Int) {word : BitVec 32}
    (htop : word &&& 0x9E000000#32 = 0x94000000#32) :
    (__DecodeA64 (real := real) pc word : SailM Unit) = __DecodeA64_BranchExcSys pc word := by
  have tag_25_4 :
      Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb word 28 25) = 10#4 :=
    sliceOfMask (lo := 25) (len := 4) htop (by decide)
  have tag_26_3 :
      Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb word 28 26) = 5#3 :=
    sliceOfMask (lo := 26) (len := 3) htop (by decide)
  have tag_25_3 :
      Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb word 27 25) = 2#3 :=
    sliceOfMask (lo := 25) (len := 3) htop (by decide)
  have tag_25_1 :
      Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb word 25 25) = 0#1 :=
    sliceOfMask (lo := 25) (len := 1) htop (by decide)
  have tag_27_1 :
      Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb word 27 27) = 0#1 :=
    sliceOfMask (lo := 27) (len := 1) htop (by decide)
  have tag_31_1 :
      Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb word 31 31) = 1#1 :=
    sliceOfMask (lo := 31) (len := 1) htop (by decide)
  rw [ArmFull.Functions.__DecodeA64]
  simp (config := { decide := true }) only [tag_25_4, tag_26_3, tag_25_3, tag_25_1, tag_27_1,
    tag_31_1, BitVec.reduceBEq, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]

/-- Certified routing through `BranchExcSys.Whole` for any arm in `Whole.entries`. -/
theorem decodeCertifiedWith {real : Type} [Sail.SailReal real]
    (pc : Int) {word mask value : BitVec 32} (s : State)
    (target : Int) (arm : Arm) (pinned : word &&& mask = value)
    (htop : word &&& 0x9E000000#32 = 0x94000000#32)
    (ready : Register.SEE.get s.regs < target)
    (excluded : List Guard) (rejects : Rejects word excluded)
    (certificate : certifiedSegment [Whole.routes] 0 mask value none target excluded = true)
    (winner : (Whole.entries pc word).find? (fun row => row.route.see == target) = some arm) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      arm.execute { s with regs := Register.SEE.set arm.route.see s.regs } := by
  rw [decodeTop_branchExcSys pc htop, Whole.exactSegment, runTerminal_eq]
  have hseg :
      runSegments terminalFallback ([Whole.entries pc word].map (runSegment word)) s =
        arm.execute { s with regs := Register.SEE.set arm.route.see s.regs } :=
findCertifiedSegment [Whole.entries pc word] 0 Nat.zero_lt_one terminalFallback s none target arm
      pinned (fun _ h => by cases h) ready excluded rejects
      (by simpa only [List.map_cons, List.map_nil, Whole.entries_routes] using certificate)
      winner
  simpa only [List.map_cons, List.map_nil] using hseg

private theorem top_of_mask {word mask value : BitVec 32}
    (pinned : word &&& mask = value)
    (hmask : mask &&& 0x9E000000#32 = 0x9E000000#32)
    (hval : value &&& 0x9E000000#32 = 0x94000000#32) :
    word &&& 0x9E000000#32 = 0x94000000#32 := by
  calc
    word &&& 0x9E000000#32 = word &&& (mask &&& 0x9E000000#32) := by rw [hmask]
    _ = (word &&& mask) &&& 0x9E000000#32 := by rw [BitVec.and_assoc]
    _ = value &&& 0x9E000000#32 := by rw [pinned]
    _ = 0x94000000#32 := hval

theorem decode_dcps1 {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32) (s : State)
    (hw : w &&& 0xFFE0001F#32 = 0xD4A00001#32) (hsee : Register.SEE.get s.regs < 192) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_dcps1_aarch64_instrs_system_exceptions_debug_exception (fld w 0 2) (fld w 5 16)
        { s with regs := Register.SEE.set 192 s.regs } :=
  decodeCertifiedWith pc s 192 _ hw (top_of_mask hw (by decide) (by decide)) hsee []
    (fun _ h => by cases h) (by decide) rfl

theorem decode_dcps2 {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32) (s : State)
    (hw : w &&& 0xFFE0001F#32 = 0xD4A00002#32) (hsee : Register.SEE.get s.regs < 193) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_dcps2_aarch64_instrs_system_exceptions_debug_exception (fld w 0 2) (fld w 5 16)
        { s with regs := Register.SEE.set 193 s.regs } :=
  decodeCertifiedWith pc s 193 _ hw (top_of_mask hw (by decide) (by decide)) hsee []
    (fun _ h => by cases h) (by decide) rfl

theorem decode_dcps3 {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32) (s : State)
    (hw : w &&& 0xFFE0001F#32 = 0xD4A00003#32) (hsee : Register.SEE.get s.regs < 194) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_dcps3_aarch64_instrs_system_exceptions_debug_exception (fld w 0 2) (fld w 5 16)
        { s with regs := Register.SEE.set 194 s.regs } :=
  decodeCertifiedWith pc s 194 _ hw (top_of_mask hw (by decide) (by decide)) hsee []
    (fun _ h => by cases h) (by decide) rfl

theorem decode_wfet {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32) (s : State)
    (hw : w &&& 0xFFFFFFE0#32 = 0xD5031000#32) (hsee : Register.SEE.get s.regs < 1028) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_wfet_aarch64_instrs_system_sysinstwithreg_wfet (fld w 0 5)
        { s with regs := Register.SEE.set 1028 s.regs } :=
  decodeCertifiedWith pc s 1028 _ hw (top_of_mask hw (by decide) (by decide)) hsee []
    (fun _ h => by cases h) (by decide) rfl

theorem decode_wfit {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32) (s : State)
    (hw : w &&& 0xFFFFFFE0#32 = 0xD5031020#32) (hsee : Register.SEE.get s.regs < 1029) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_wfit_aarch64_instrs_system_sysinstwithreg_wfit (fld w 0 5)
        { s with regs := Register.SEE.set 1029 s.regs } :=
  decodeCertifiedWith pc s 1029 _ hw (top_of_mask hw (by decide) (by decide)) hsee []
    (fun _ h => by cases h) (by decide) rfl

theorem decode_sys {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32) (s : State)
    (hw : w &&& 0xFFF80000#32 = 0xD5080000#32) (hsee : Register.SEE.get s.regs < 1004) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_sys_aarch64_instrs_system_sysops (fld w 0 5) (fld w 5 3) (fld w 8 4) (fld w 12 4)
        (fld w 16 3) (fld w 21 1) { s with regs := Register.SEE.set 1004 s.regs } :=
  decodeCertifiedWith pc s 1004 _ hw (top_of_mask hw (by decide) (by decide)) hsee []
    (fun _ h => by cases h) (by decide) rfl

theorem decode_sysl {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32) (s : State)
    (hw : w &&& 0xFFF80000#32 = 0xD5280000#32) (hsee : Register.SEE.get s.regs < 1005) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_sysl_aarch64_instrs_system_sysops (fld w 0 5) (fld w 5 3) (fld w 8 4) (fld w 12 4)
        (fld w 16 3) (fld w 21 1) { s with regs := Register.SEE.set 1005 s.regs } :=
  decodeCertifiedWith pc s 1005 _ hw (top_of_mask hw (by decide) (by decide)) hsee []
    (fun _ h => by cases h) (by decide) rfl

theorem decode_sysp {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32) (s : State)
    (hw : w &&& 0xFFF80000#32 = 0xD5480000#32) (hsee : Register.SEE.get s.regs < 1006) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_sysp_aarch64_instrs_system_sysops_128 (fld w 0 5) (fld w 5 3) (fld w 8 4) (fld w 12 4)
        (fld w 16 3) (fld w 21 1) { s with regs := Register.SEE.set 1006 s.regs } :=
  decodeCertifiedWith pc s 1006 _ hw (top_of_mask hw (by decide) (by decide)) hsee []
    (fun _ h => by cases h) (by decide) rfl

theorem decode_mrs {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32) (s : State)
    (hw : w &&& 0xFFF00000#32 = 0xD5300000#32) (hsee : Register.SEE.get s.regs < 701) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_mrs_aarch64_instrs_system_register_system (fld w 0 5) (fld w 5 3) (fld w 8 4)
        (fld w 12 4) (fld w 16 3) (fld w 19 1) (fld w 21 1)
        { s with regs := Register.SEE.set 701 s.regs } :=
  decodeCertifiedWith pc s 701 _ hw (top_of_mask hw (by decide) (by decide)) hsee []
    (fun _ h => by cases h) (by decide) rfl

theorem decode_msr {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32) (s : State)
    (hw : w &&& 0xFFF00000#32 = 0xD5100000#32) (hsee : Register.SEE.get s.regs < 702) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_msr_reg_aarch64_instrs_system_register_system (fld w 0 5) (fld w 5 3) (fld w 8 4)
        (fld w 12 4) (fld w 16 3) (fld w 19 1) (fld w 21 1)
        { s with regs := Register.SEE.set 702 s.regs } :=
  decodeCertifiedWith pc s 702 _ hw (top_of_mask hw (by decide) (by decide)) hsee []
    (fun _ h => by cases h) (by decide) rfl

theorem decode_msr_imm {real : Type} [Sail.SailReal real] (pc : Int) (w : BitVec 32) (s : State)
    (hw : w &&& 0xFFF8F01F#32 = 0xD500401F#32)
    (hne1 : w ≠ 0xD500405F#32) (hne2 : w ≠ 0xD500401F#32)
    (hsee : Register.SEE.get s.regs < 703) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      decode_msr_imm_aarch64_instrs_system_register_cpsr (fld w 5 3) (fld w 8 4) (fld w 16 3)
        { s with regs := Register.SEE.set 703 s.regs } := by
  refine decodeCertifiedWith pc s 703 _ hw (top_of_mask hw (by decide) (by decide)) hsee
    [.slice 0 32 0xD500405F#32, .slice 0 32 0xD500401F#32] ?_ (by decide) rfl
  intro g hg
  rcases List.mem_cons.1 hg with rfl | hg
  · simp [Guard.test, fld, hne1]
  rcases List.mem_cons.1 hg with rfl | hg
  · simp [Guard.test, fld, hne2]
  cases hg

end IsaWitness.ModelIface.Decode.MissingSys
