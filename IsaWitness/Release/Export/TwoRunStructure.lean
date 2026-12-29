/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Core.Export.SailLib
public import IsaWitness.Release.Export.FormsStepSimdStructure
public import IsaWitness.Release.Export.Walk.VectorLoad
public import IsaWitness.Release.Export.TwoRunSimdSteps

/-! LD1 to LD4 and ST1 to ST4, for whole registers, for one lane, and for one element in all lanes (LD1R to LD4R), also with a moved pointer: which
part goes to which register and lane, in which order, and the value of each lane. The register after v31 is v0.
The order is that of the model: Arm promises no order of the parts to other observers. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.TwoRunStructure
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.SimdStructure IsaWitness.Forms.Impl.LdstKit
set_option autoImplicit false
set_option maxRecDepth 16000

theorem ld1_program (x : Ld1.Fields) {fmt : StructureShape} (valid : Ld1.operands x = some fmt) :
    Ld1.exec.prog x = structureProg (memorySize x.q x.size) fmt true x.rn (target x.rt) := by
  simp only [Ld1.exec, Ld1.program, multipleProg, valid]

theorem st1_program (x : St1.Fields) {fmt : StructureShape} (valid : St1.operands x = some fmt) :
    St1.exec.prog x = structureProg (memorySize x.q x.size) fmt false x.rn (target x.rt) := by
  simp only [St1.exec, St1.program, multipleProg, valid]

theorem ld1MultiplePost_program (x : Ld1MultiplePost.Fields) {fmt : StructureShape} (valid : Ld1MultiplePost.operands x = some fmt) :
    Ld1MultiplePost.exec.prog x = structurePostProg (memorySize x.q x.size) fmt x.rn x.rm (target x.rt) := by
  simp only [Ld1MultiplePost.exec, Ld1MultiplePost.program, valid]

theorem st1MultiplePost_program (x : St1MultiplePost.Fields) {fmt : StructureShape} (valid : St1MultiplePost.operands x = some fmt) :
    St1MultiplePost.exec.prog x = structurePostStoreProg (memorySize x.q x.size) fmt x.rn x.rm (target x.rt) := by
  simp only [St1MultiplePost.exec, St1MultiplePost.program, valid]

theorem ld1Lane_program (x : Ld1Lane.Fields) {fmt : SingleStructureFormat true} (valid : Ld1Lane.operands x = some fmt) :
    Ld1Lane.exec.prog x = singleStructureProg true fmt x.rn none (target x.rt) := by
  simp only [Ld1Lane.exec, Ld1Lane.program, valid]

theorem st1Lane_program (x : St1Lane.Fields) {fmt : SingleStructureFormat false} (valid : St1Lane.operands x = some fmt) :
    St1Lane.exec.prog x = singleStructureNProg 1 false fmt x.rn none (target x.rt) := by
  simp only [St1Lane.exec, St1Lane.program, valid]

theorem ld1LanePost_program (x : Ld1LanePost.Fields) {fmt : SingleStructureFormat true} (valid : Ld1LanePost.operands x = some fmt) :
    Ld1LanePost.exec.prog x = singleStructureNProg 1 true fmt x.rn (some x.rm) (target x.rt) := by
  simp only [Ld1LanePost.exec, Ld1LanePost.program, valid]

theorem st1LanePost_program (x : St1LanePost.Fields) {fmt : SingleStructureFormat false} (valid : St1LanePost.operands x = some fmt) :
    St1LanePost.exec.prog x = singleStructureProg false fmt x.rn (some x.rm) (target x.rt) := by
  simp only [St1LanePost.exec, St1LanePost.program, valid]

theorem ld1Replicate_program (x : Ld1Replicate.Fields) {fmt : SingleStructureFormat true} (valid : Ld1Replicate.operands x = some fmt) :
    Ld1Replicate.exec.prog x = singleStructureNProg 1 true fmt x.rn none (target x.rt) := by
  simp only [Ld1Replicate.exec, Ld1Replicate.program, valid]

theorem ld1ReplicatePost_program (x : Ld1ReplicatePost.Fields) {fmt : SingleStructureFormat true} (valid : Ld1ReplicatePost.operands x = some fmt) :
    Ld1ReplicatePost.exec.prog x = singleStructureNProg 1 true fmt x.rn (some x.rm) (target x.rt) := by
  simp only [Ld1ReplicatePost.exec, Ld1ReplicatePost.program, valid]

theorem ld2_program (x : Ld2.Fields) {fmt : StructureShape} (valid : Ld2.operands x = some fmt) :
    Ld2.exec.prog x = structureProg (memorySize x.q x.size) fmt true x.rn (target x.rt) := by
  simp only [Ld2.exec, Ld2.program, multipleProg, valid]

theorem st2_program (x : St2.Fields) {fmt : StructureShape} (valid : St2.operands x = some fmt) :
    St2.exec.prog x = structureProg (memorySize x.q x.size) fmt false x.rn (target x.rt) := by
  simp only [St2.exec, St2.program, multipleProg, valid]

theorem ld2MultiplePost_program (x : Ld2MultiplePost.Fields) {fmt : StructureShape} (valid : Ld2MultiplePost.operands x = some fmt) :
    Ld2MultiplePost.exec.prog x = structurePostProg (memorySize x.q x.size) fmt x.rn x.rm (target x.rt) := by
  simp only [Ld2MultiplePost.exec, Ld2MultiplePost.program, valid]

theorem st2MultiplePost_program (x : St2MultiplePost.Fields) {fmt : StructureShape} (valid : St2MultiplePost.operands x = some fmt) :
    St2MultiplePost.exec.prog x = structurePostStoreProg (memorySize x.q x.size) fmt x.rn x.rm (target x.rt) := by
  simp only [St2MultiplePost.exec, St2MultiplePost.program, valid]

theorem ld2Lane_program (x : Ld2Lane.Fields) {fmt : SingleStructureFormat true} (valid : Ld2Lane.operands x = some fmt) :
    Ld2Lane.exec.prog x = singleStructureNProg 2 true fmt x.rn none (target x.rt) := by
  simp only [Ld2Lane.exec, Ld2Lane.program, valid]

theorem st2Lane_program (x : St2Lane.Fields) {fmt : SingleStructureFormat false} (valid : St2Lane.operands x = some fmt) :
    St2Lane.exec.prog x = singleStructureNProg 2 false fmt x.rn none (target x.rt) := by
  simp only [St2Lane.exec, St2Lane.program, valid]

theorem ld2LanePost_program (x : Ld2LanePost.Fields) {fmt : SingleStructureFormat true} (valid : Ld2LanePost.operands x = some fmt) :
    Ld2LanePost.exec.prog x = singleStructureNProg 2 true fmt x.rn (some x.rm) (target x.rt) := by
  simp only [Ld2LanePost.exec, Ld2LanePost.program, valid]

theorem st2LanePost_program (x : St2LanePost.Fields) {fmt : SingleStructureFormat false} (valid : St2LanePost.operands x = some fmt) :
    St2LanePost.exec.prog x = singleStructureNProg 2 false fmt x.rn (some x.rm) (target x.rt) := by
  simp only [St2LanePost.exec, St2LanePost.program, valid]

theorem ld2Replicate_program (x : Ld2Replicate.Fields) {fmt : SingleStructureFormat true} (valid : Ld2Replicate.operands x = some fmt) :
    Ld2Replicate.exec.prog x = singleStructureNProg 2 true fmt x.rn none (target x.rt) := by
  simp only [Ld2Replicate.exec, Ld2Replicate.program, valid]

theorem ld2ReplicatePost_program (x : Ld2ReplicatePost.Fields) {fmt : SingleStructureFormat true} (valid : Ld2ReplicatePost.operands x = some fmt) :
    Ld2ReplicatePost.exec.prog x = singleStructureNProg 2 true fmt x.rn (some x.rm) (target x.rt) := by
  simp only [Ld2ReplicatePost.exec, Ld2ReplicatePost.program, valid]

theorem ld3_program (x : Ld3.Fields) {fmt : StructureShape} (valid : Ld3.operands x = some fmt) :
    Ld3.exec.prog x = structureProg (memorySize x.q x.size) fmt true x.rn (target x.rt) := by
  simp only [Ld3.exec, Ld3.program, multipleProg, valid]

theorem st3_program (x : St3.Fields) {fmt : StructureShape} (valid : St3.operands x = some fmt) :
    St3.exec.prog x = structureProg (memorySize x.q x.size) fmt false x.rn (target x.rt) := by
  simp only [St3.exec, St3.program, multipleProg, valid]

theorem ld3MultiplePost_program (x : Ld3MultiplePost.Fields) {fmt : StructureShape} (valid : Ld3MultiplePost.operands x = some fmt) :
    Ld3MultiplePost.exec.prog x = structurePostProg (memorySize x.q x.size) fmt x.rn x.rm (target x.rt) := by
  simp only [Ld3MultiplePost.exec, Ld3MultiplePost.program, valid]

theorem st3MultiplePost_program (x : St3MultiplePost.Fields) {fmt : StructureShape} (valid : St3MultiplePost.operands x = some fmt) :
    St3MultiplePost.exec.prog x = structurePostStoreProg (memorySize x.q x.size) fmt x.rn x.rm (target x.rt) := by
  simp only [St3MultiplePost.exec, St3MultiplePost.program, valid]

theorem ld3Lane_program (x : Ld3Lane.Fields) {fmt : SingleStructureFormat true} (valid : Ld3Lane.operands x = some fmt) :
    Ld3Lane.exec.prog x = singleStructureNProg 3 true fmt x.rn none (target x.rt) := by
  simp only [Ld3Lane.exec, Ld3Lane.program, valid]

theorem st3Lane_program (x : St3Lane.Fields) {fmt : SingleStructureFormat false} (valid : St3Lane.operands x = some fmt) :
    St3Lane.exec.prog x = singleStructureNProg 3 false fmt x.rn none (target x.rt) := by
  simp only [St3Lane.exec, St3Lane.program, valid]

theorem ld3LanePost_program (x : Ld3LanePost.Fields) {fmt : SingleStructureFormat true} (valid : Ld3LanePost.operands x = some fmt) :
    Ld3LanePost.exec.prog x = singleStructureNProg 3 true fmt x.rn (some x.rm) (target x.rt) := by
  simp only [Ld3LanePost.exec, Ld3LanePost.program, valid]

theorem st3LanePost_program (x : St3LanePost.Fields) {fmt : SingleStructureFormat false} (valid : St3LanePost.operands x = some fmt) :
    St3LanePost.exec.prog x = singleStructureNProg 3 false fmt x.rn (some x.rm) (target x.rt) := by
  simp only [St3LanePost.exec, St3LanePost.program, valid]

theorem ld3Replicate_program (x : Ld3Replicate.Fields) {fmt : SingleStructureFormat true} (valid : Ld3Replicate.operands x = some fmt) :
    Ld3Replicate.exec.prog x = singleStructureNProg 3 true fmt x.rn none (target x.rt) := by
  simp only [Ld3Replicate.exec, Ld3Replicate.program, valid]

theorem ld3ReplicatePost_program (x : Ld3ReplicatePost.Fields) {fmt : SingleStructureFormat true} (valid : Ld3ReplicatePost.operands x = some fmt) :
    Ld3ReplicatePost.exec.prog x = singleStructureNProg 3 true fmt x.rn (some x.rm) (target x.rt) := by
  simp only [Ld3ReplicatePost.exec, Ld3ReplicatePost.program, valid]

theorem ld4_program (x : Ld4.Fields) {fmt : StructureShape} (valid : Ld4.operands x = some fmt) :
    Ld4.exec.prog x = structureProg (memorySize x.q x.size) fmt true x.rn (target x.rt) := by
  simp only [Ld4.exec, Ld4.program, multipleProg, valid]

theorem st4_program (x : St4.Fields) {fmt : StructureShape} (valid : St4.operands x = some fmt) :
    St4.exec.prog x = structureProg (memorySize x.q x.size) fmt false x.rn (target x.rt) := by
  simp only [St4.exec, St4.program, multipleProg, valid]

theorem ld4MultiplePost_program (x : Ld4MultiplePost.Fields) {fmt : StructureShape} (valid : Ld4MultiplePost.operands x = some fmt) :
    Ld4MultiplePost.exec.prog x = structurePostProg (memorySize x.q x.size) fmt x.rn x.rm (target x.rt) := by
  simp only [Ld4MultiplePost.exec, Ld4MultiplePost.program, valid]

theorem st4MultiplePost_program (x : St4MultiplePost.Fields) {fmt : StructureShape} (valid : St4MultiplePost.operands x = some fmt) :
    St4MultiplePost.exec.prog x = structurePostStoreProg (memorySize x.q x.size) fmt x.rn x.rm (target x.rt) := by
  simp only [St4MultiplePost.exec, St4MultiplePost.program, valid]

theorem ld4Lane_program (x : Ld4Lane.Fields) {fmt : SingleStructureFormat true} (valid : Ld4Lane.operands x = some fmt) :
    Ld4Lane.exec.prog x = singleStructureNProg 4 true fmt x.rn none (target x.rt) := by
  simp only [Ld4Lane.exec, Ld4Lane.program, valid]

theorem st4Lane_program (x : St4Lane.Fields) {fmt : SingleStructureFormat false} (valid : St4Lane.operands x = some fmt) :
    St4Lane.exec.prog x = singleStructureNProg 4 false fmt x.rn none (target x.rt) := by
  simp only [St4Lane.exec, St4Lane.program, valid]

theorem ld4LanePost_program (x : Ld4LanePost.Fields) {fmt : SingleStructureFormat true} (valid : Ld4LanePost.operands x = some fmt) :
    Ld4LanePost.exec.prog x = singleStructureNProg 4 true fmt x.rn (some x.rm) (target x.rt) := by
  simp only [Ld4LanePost.exec, Ld4LanePost.program, valid]

theorem st4LanePost_program (x : St4LanePost.Fields) {fmt : SingleStructureFormat false} (valid : St4LanePost.operands x = some fmt) :
    St4LanePost.exec.prog x = singleStructureNProg 4 false fmt x.rn (some x.rm) (target x.rt) := by
  simp only [St4LanePost.exec, St4LanePost.program, valid]

theorem ld4Replicate_program (x : Ld4Replicate.Fields) {fmt : SingleStructureFormat true} (valid : Ld4Replicate.operands x = some fmt) :
    Ld4Replicate.exec.prog x = singleStructureNProg 4 true fmt x.rn none (target x.rt) := by
  simp only [Ld4Replicate.exec, Ld4Replicate.program, valid]

theorem ld4ReplicatePost_program (x : Ld4ReplicatePost.Fields) {fmt : SingleStructureFormat true} (valid : Ld4ReplicatePost.operands x = some fmt) :
    Ld4ReplicatePost.exec.prog x = singleStructureNProg 4 true fmt x.rn (some x.rm) (target x.rt) := by
  simp only [Ld4ReplicatePost.exec, Ld4ReplicatePost.program, valid]

open IsaWitness.Std (State ModelGen)
open IsaWitness.Release.Export.SvebM1b
open IsaWitness.Release.Export.KitLdpPost (baseVal)
open IsaWitness.Release.TwoRun.Simd (Access accessEnd)
open IsaWitness.Release.Export.TwoRunSimdSteps (checkAccess afterAccess)
set_option maxHeartbeats 4500000

/-- Run the checks, descriptor setup and base read. No memory operation has run yet. -/
theorem structurePrefix (i j l : Nat) (load : Bool) (rn : BitVec 5) (tc : Bool)
    (k : ArmFull.AccessDescriptor → BitVec 64 → IsaWitness.Std.Prog) (s : State)
    (enabled : Access s.regs) (sp : rn.toNat = 31 → spBad s.regs = false) :
    ∃ (st : State) (D : ArmFull.AccessDescriptor), st.regs = s.regs ∧ st.mem = s.mem ∧
      (structureBaseProg [i,j,l] load rn tc k).run s =
        (k (Mem.accASIMD0 (structureOp load) false tc D st.regs) (baseVal rn st.regs)).run st := by
  unfold structureBaseProg
  let a := accessEnd s
  obtain ⟨ea, ma⟩ := afterAccess s
  have ha := checkAccess (BtiStep.bumps [i,j,l]
    (Mem.accASIMDProg (structureOp load) false tc fun acc => baseProg rn (k acc))) s enabled
  erw [ha]
  simp only [BtiStep.bumps, List.foldr, Mem.accASIMDProg]
  obtain ⟨b, hb, eb, mb⟩ := run_bump i a
  obtain ⟨c, hc, ec, mc⟩ := run_bump j b
  obtain ⟨d, hd, ed, md⟩ := run_bump l c
  obtain ⟨D, e, he, ee, me⟩ := run_choose 769 (.model ModelGen.AccessDescriptor) (by intro label state; exact ⟨_, rfl⟩) d
  obtain ⟨f, hf, ef, mf⟩ := run_skip Mem.accVectorSites e
  rw [hb, hc, hd, he, hf, run_peek]
  have regs := ef.trans (ee.trans (ed.trans (ec.trans (eb.trans ea))))
  have mem := mf.trans (me.trans (md.trans (mc.trans (mb.trans ma))))
  unfold baseProg baseVal
  by_cases h : rn.toNat = 31
  · obtain ⟨g, hg, eg, mg⟩ := run_bump 1352 f
    obtain ⟨t, ht, et, mt⟩ := run_skip (fun r => regime0Sites r ++ [667]) g
    refine ⟨t, D, et.trans (eg.trans regs), mt.trans (mg.trans mem), ?_⟩
    have good : spBad t.regs = false := by rw [et, eg, regs]; exact sp h
    simp only [h, ite_true, spCheckProg, hg, ht, run_test, good, Bool.false_eq_true, ite_false, run_peek]
    rw [et, eg]
  · refine ⟨f, D, regs, mem, ?_⟩
    simp only [h, ite_false, run_peek]

/-- The size of the register is a whole number of elements. -/
theorem fullBits (sz : StructureSize) : sz.lane.bits * sz.elements = sz.bits := by
  rcases sz with ⟨q,l⟩
  cases q <;> cases l <;> decide

theorem castBit {n m : Nat} (x : BitVec n) (eq : n = m) (i : Nat) :
    (Sail.BitVec.castWidth x : BitVec m).getLsbD i = x.getLsbD i := by
  subst m
  exact congrArg (fun y : BitVec n => y.getLsbD i) (IsaWitness.ModelIface.Core.Export.sailLibLaws.castWidth_eq x)

theorem repeatedLane_lane (sz : StructureSize) (d : BitVec sz.lane.bits)
    (j : Nat) (hj : j < sz.elements) :
    (repeatedLane sz d).extractLsb' (j * sz.lane.bits) sz.lane.bits = d := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have bound : j * sz.lane.bits + i < sz.lane.bits * sz.elements := by
    rw [Nat.mul_comm sz.lane.bits]
    exact Nat.lt_of_lt_of_le (by rw [Nat.succ_mul]; omega)
      (Nat.mul_le_mul_right sz.lane.bits hj)
  rw [BitVec.getLsbD_extractLsb', repeatedLane, castBit _ (fullBits sz)]
  have copies : Sail.BitVec.replicateBits d sz.elements = BitVec.replicate sz.elements d := rfl
  rw [copies, BitVec.getLsbD_replicate, Nat.mul_add_mod', Nat.mod_eq_of_lt hi]
  simp [hi, bound]

/-- The post-indexed program uses the same broadcast. -/
theorem repeatedLaneN_value (sz : StructureSize) (d : BitVec sz.lane.bits) :
    repeatedLaneN sz d = repeatedLane sz d := rfl

theorem narrow_high (x : BitVec 64) :
    (x.zeroExtend 128).extractLsb' 64 64 = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

theorem structureElemRead_value (sz : StructureSize) (e : Nat) (v : BitVec sz.bits) :
    structureElemRead sz e v = v.extractLsb' (e * sz.lane.bits) sz.lane.bits := by
  have pos : 0 < sz.lane.bits := by cases sz with | mk q l => cases q <;> cases l <;> decide
  have hi : Sail.Int.toNatChecked (↑e * ↑sz.lane.bits + ↑sz.lane.bits - 1) =
      e * sz.lane.bits + sz.lane.bits - 1 := by
    rw [← Int.natCast_mul]
    rw [IsaWitness.ModelIface.Core.Export.sailLibLaws.toNatChecked_of_nonneg _ (by omega)]
    omega
  have lo : Sail.Int.toNatChecked (↑e * ↑sz.lane.bits) = e * sz.lane.bits := by
    rw [← Int.natCast_mul]
    rw [IsaWitness.ModelIface.Core.Export.sailLibLaws.toNatChecked_of_nonneg _ (by omega)]
    omega
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  unfold structureElemRead
  rw [IsaWitness.ModelIface.SailEq.extractLsb_eq]
  unfold BitVec.extractLsb
  rw [hi, lo]
  rw [castBit _ (by omega), show e * sz.lane.bits + sz.lane.bits - 1 - e * sz.lane.bits + 1 = sz.lane.bits by omega]

theorem putBit {w n : Nat} (x : BitVec w) (d : BitVec n) (off len i : Nat)
    (same : len = n) (bound : i < w) :
    (Sail.BitVec.updateSubrange' x off len (Sail.BitVec.castWidth d)).getLsbD i =
      if off ≤ i ∧ i < off + n then d.getLsbD (i - off) else x.getLsbD i := by
  subst len
  rw [IsaWitness.ModelIface.Core.Export.sailLibLaws.castWidth_eq d]
  simp only [IsaWitness.ModelIface.SailEq.updateSubrange'_eq, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, bound, decide_true, Bool.true_and]
  by_cases lo : i < off
  · simp [lo, Nat.not_le_of_gt lo]
  have le : off ≤ i := by omega
  have lt : i - off < w := by omega
  by_cases hi : i < off + n
  · simp [lo, le, hi, lt, show i - off < n by omega]
  · simp [lo, le, hi, BitVec.getLsbD_of_ge d (i - off) (by omega), show ¬ i - off < n by omega]

theorem structureElemPut_value (sz : StructureSize) (e : Nat) (v : BitVec sz.bits)
    (d : BitVec sz.lane.bits) (i : Nat) (hi : i < sz.bits) :
    (structureElemPut sz e v d).getLsbD i =
      if e * sz.lane.bits ≤ i ∧ i < e * sz.lane.bits + sz.lane.bits
      then d.getLsbD (i - e * sz.lane.bits) else v.getLsbD i := by
  have pos : 0 < sz.lane.bits := by rcases sz with ⟨q,l⟩; cases q <;> cases l <;> decide
  have top : Sail.Int.toNatChecked ((↑e + 1) * ↑sz.lane.bits - 1) =
      e * sz.lane.bits + sz.lane.bits - 1 := by
    rw [Int.add_mul, Int.one_mul, ← Int.natCast_mul]
    rw [IsaWitness.ModelIface.Core.Export.sailLibLaws.toNatChecked_of_nonneg _ (by omega)]
    omega
  have lo : Sail.Int.toNatChecked (↑e * ↑sz.lane.bits) = e * sz.lane.bits := by
    rw [← Int.natCast_mul]
    rw [IsaWitness.ModelIface.Core.Export.sailLibLaws.toNatChecked_of_nonneg _ (by omega)]
    omega
  unfold structureElemPut
  rw [castBit _ rfl, IsaWitness.ModelIface.SailEq.updateSubrange_eq, top, lo]
  exact putBit _ _ _ _ _ (by omega) hi

theorem structureElemPut_lane (sz : StructureSize) (e : Nat) (v : BitVec sz.bits)
    (d : BitVec sz.lane.bits) (j : Nat) (hj : j < sz.elements) :
    (structureElemPut sz e v d).extractLsb' (j * sz.lane.bits) sz.lane.bits =
      if j = e then d else structureElemRead sz j v := by
  rw [structureElemRead_value]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have bound : j * sz.lane.bits + i < sz.bits := by
    apply Nat.lt_of_lt_of_le (m := (j+1) * sz.lane.bits) (by rw [Nat.succ_mul]; omega)
    rw [← fullBits sz, Nat.mul_comm sz.lane.bits]
    exact Nat.mul_le_mul_right _ hj
  rw [BitVec.getLsbD_extractLsb', structureElemPut_value _ _ _ _ _ bound]
  split
  · rename_i inside
    have eq : j = e := by
      rcases Nat.lt_trichotomy j e with a|a|a
      · have lt := Nat.mul_le_mul_right sz.lane.bits a
        rw [Nat.succ_mul] at lt
        omega
      · exact a
      · have lt := Nat.mul_le_mul_right sz.lane.bits a
        rw [Nat.succ_mul] at lt
        omega
    simp [eq, hi]
  · rename_i outside
    have ne : j ≠ e := by intro eq; subst j; omega
    rw [ite_eq_right ne, BitVec.getLsbD_extractLsb']

/-- A memory operation in program order. `none` broadcasts the element. -/
structure Part where
  reg : Fin 32
  lane : Option Nat

def columns : Nat → Fin 32 → Option Nat → List Part
  | 0, _, _ => []
  | n+1, r, e => ⟨r,e⟩ :: columns n (nextVectorReg r) e

def blocks (f : Nat → List Part) : Nat → Nat → List Part
  | _, 0 => []
  | i, n+1 => f i ++ blocks f (i+1) n

/-- LD1/ST1 iterate over registers, then elements. Interleaved forms
iterate over elements, then the registers of each structure. -/
def order (sz : StructureSize) (fmt : StructureShape) (rt : Fin 32) : List Part :=
  blocks (fun r => blocks (fun e => columns fmt.registers (rotateRegister rt r) (some e))
    0 sz.elements) 0 fmt.repeats

theorem columns_length (n : Nat) (rt : Fin 32) (e : Option Nat) :
    (columns n rt e).length = n := by
  induction n generalizing rt <;> simp_all [columns]

theorem blocks_length (f : Nat → List Part) (m : Nat) (h : ∀ i, (f i).length = m) (i n : Nat) :
    (blocks f i n).length = n * m := by
  induction n generalizing i with
  | zero => simp [blocks]
  | succ n ih => rw [blocks, List.length_append, h, ih, Nat.succ_mul, Nat.add_comm]

theorem order_length (sz : StructureSize) (fmt : StructureShape) (rt : Fin 32) :
    (order sz fmt rt).length = fmt.repeats * (sz.elements * fmt.registers) :=
  blocks_length _ _ (fun _ => blocks_length _ _ (fun _ => columns_length ..) _ _) _ _

abbrev Addr := BitVec 64
abbrev Program := IsaWitness.Std.Prog

def piece (sz : StructureSize) (load : Bool) (base : Addr) (acc : ArmFull.AccessDescriptor)
    (p : Part) (off : Addr) (next : Program) : Program :=
  if load then
    match p.lane with
    | none => replicateProgN sz p.reg (base + off) acc next
    | some e => loadStructureLane sz e p.reg (base + off) acc next
  else storeStructureLane sz (p.lane.getD 0) p.reg (base + off) acc next

def advance (sz : StructureSize) (off : Addr) : Addr :=
  Sail.BitVec.addInt off sz.lane.bytes

def transfers (sz : StructureSize) (load : Bool) (base : Addr) (acc : ArmFull.AccessDescriptor) :
    List Part → Addr → (Addr → Program) → Program
  | [], off, k => k off
  | p::ps, off, k => piece sz load base acc p off (transfers sz load base acc ps (advance sz off) k)

variable (sz : StructureSize) (load : Bool) (base : Addr) (acc : ArmFull.AccessDescriptor)

theorem transfers_append (ps qs : List Part) (off : Addr) (k : Addr → Program) :
    transfers sz load base acc (ps ++ qs) off k =
      transfers sz load base acc ps off (fun o => transfers sz load base acc qs o k) := by
  induction ps generalizing off with
  | nil => rfl
  | cons p ps ih => simp only [List.cons_append, transfers, ih]

/-- Flatten one of the outer loops. -/
theorem flatten (body : Nat → Addr → (Addr → Program) → Program) (f : Nat → List Part)
    (eq : ∀ i off k, body i off k = transfers sz load base acc (f i) off k)
    (start n : Nat) (off : Addr) (k : Addr → Program) :
    RangeTransfer.programFrom start n body off k =
      transfers sz load base acc (blocks f start n) off k := by
  induction n generalizing start off with
  | zero => rfl
  | succ n ih =>
    rw [RangeTransfer.programFrom.eq_2, blocks, transfers_append, eq]
    exact congrArg (transfers sz load base acc (f start) off) (funext fun x => ih _ x)

/-- The innermost loop advances the address and wraps the register number. -/
theorem flattenColumns (body : Nat → StructureCursor → (StructureCursor → Program) → Program)
    (e : Option Nat)
    (eq : ∀ i off r k, body i (off,r) k =
      piece sz load base acc ⟨r,e⟩ off (k (advance sz off,nextVectorReg r)))
    (start n : Nat) (off : Addr) (r : Fin 32) (k : Addr → Program) :
    RangeTransfer.programFrom start n body (off,r) (fun c => k c.1) =
      transfers sz load base acc (columns n r e) off k := by
  induction n generalizing start off r with
  | zero => rfl
  | succ n ih => rw [RangeTransfer.programFrom.eq_2, columns, transfers, eq, ih]

theorem structureTransfers_order (fmt : StructureShape) (rt : Fin 32) (off : Addr) (k : Addr → Program) :
    structureTransfers sz fmt load base acc rt off k = transfers sz load base acc (order sz fmt rt) off k := by
  unfold structureTransfers order RangeTransfer.program
  apply flatten
  intro r a rest
  unfold structureElements RangeTransfer.program
  apply flatten
  intro e b next
  unfold structureRegisters RangeTransfer.program
  apply flattenColumns
  intro i o t h
  cases load <;> rfl

theorem lane_order (l : StructureLaneSize) (e : Fin (StructureSize.elements ⟨true,l⟩))
    (n : Nat) (rt : Fin 32) (k : Addr → Program) :
    transferLoopProg n load (.lane l e) rt base acc k =
      transfers ⟨true,l⟩ load base acc (columns n rt (some e.val)) 0 k := by
  simp only [transferLoopProg, RangeTransfer.program]
  apply flattenColumns
  intro i o t h
  cases load <;> rfl

theorem replicate_order (n : Nat) (rt : Fin 32) (k : Addr → Program) :
    transferLoopProg n true (.replicate sz) rt base acc k =
      transfers sz true base acc (columns n rt none) 0 k := by
  simp only [transferLoopProg, RangeTransfer.program]
  apply flattenColumns
  intros
  rfl

/-- Same sequence for base-only and post-indexed transfers. -/
def body (i j l : Nat) (sz : StructureSize) (load : Bool) (rn : BitVec 5)
    (post : Option (BitVec 5)) (ps : List Part) : Program :=
  structureBaseProg [i,j,l] load rn (structureTag rn post) fun acc b =>
    transfers sz load b acc ps 0 (structureExitProg rn post b)

theorem multiple_body (fmt : StructureShape) (rn : BitVec 5) (rt : Fin 32) :
    structureProg sz fmt load rn rt =
      body 4362 4363 4364 sz load rn none (order sz fmt rt) := by
  unfold body
  simp only [← structureTransfers_order]
  rfl

theorem multipleLoadPost_body (fmt : StructureShape) (rn rm : BitVec 5) (rt : Fin 32) :
    structurePostProg sz fmt rn rm rt =
      body 4362 4363 4364 sz true rn (some rm) (order sz fmt rt) := by
  unfold body
  simp only [← structureTransfers_order]
  rfl

theorem multipleStorePost_body (fmt : StructureShape) (rn rm : BitVec 5) (rt : Fin 32) :
    structurePostStoreProg sz fmt rn rm rt =
      body 4362 4363 4364 sz false rn (some rm) (order sz fmt rt) := by
  unfold body
  simp only [← structureTransfers_order]
  rfl

theorem lane_body (n : Nat) (l : StructureLaneSize) (e : Fin (StructureSize.elements ⟨true,l⟩))
    (rn : BitVec 5) (post : Option (BitVec 5)) (rt : Fin 32) :
    singleStructureNProg n load (.lane l e) rn post rt =
      body 4335 4336 4337 ⟨true,l⟩ load rn post (columns n rt (some e.val)) := by
  simp only [body, singleStructureNProg, lane_order]

theorem replicate_body (n : Nat) (rn : BitVec 5) (post : Option (BitVec 5)) (rt : Fin 32) :
    singleStructureNProg n true (.replicate sz) rn post rt =
      body 4335 4336 4337 sz true rn post (columns n rt none) := by
  simp only [body, singleStructureNProg, replicate_order]

end IsaWitness.Release.Export.TwoRunStructure
end
