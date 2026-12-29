/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunWalkPair32LdpW
public import IsaWitness.Release.Export.KitStpW
public import IsaWitness.Release.Export.KitStpPost

/-! Scalar pair transfers with writeback. The load proof adapts the offset
proof of pairLoadW_run, with the base write between setPair and speTail. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.TwoRunPairMoved
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.ModelIface.Model
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.SvebM1b
open IsaWitness.Release.Export.KitStp
open IsaWitness.Release.Export.KitLdpPost (baseVal)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem writeBack (rn : BitVec 5) (a : BitVec 64) (s : State) :
    (IsaWitness.Forms.Impl.LdstKit.wbTail rn true false a).run s =
      .ok () {s with regs := stpRegs rn true a s.regs} := by
  unfold IsaWitness.Forms.Impl.LdstKit.wbTail IsaWitness.Forms.Impl.LdstKit.setBase IsaWitness.Forms.Impl.LdstKit.speTail stpRegs
  simp only [↓reduceIte, Bool.false_eq_true]
  split <;> (first | unfold IsaWitness.Forms.Impl.LdstKit.setSP | unfold IsaWitness.Forms.Impl.LdstKit.setX) <;> rw [run_setRegs, run_test] <;>
    dsimp only <;> split <;> first | rfl | rw [run_setRegs]; rfl

def loaded (d e : BitVec 5) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 32 * 8)) (r : Regs) : Regs :=
  let h := IsaWitness.Forms.Impl.LdstKit.halves 32 (IsaWitness.Forms.Impl.LdstKit.bigEnd r) (Sail.BitVec.castWidth v)
  IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 e (IsaWitness.Forms.Impl.LdstKit.pval false h.2)
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d (IsaWitness.Forms.Impl.LdstKit.pval false h.1) r)

theorem loaded_frame (d e : BitVec 5) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 32 * 8)) (r : Regs) :
    (loaded d e v r)._PC = r._PC ∧
    Register.__BranchTaken.get (loaded d e v r) = Register.__BranchTaken.get r ∧
    (loaded d e v r).PSTATE = r.PSTATE ∧ (loaded d e v r).SP_EL0 = r.SP_EL0 ∧
    (loaded d e v r)._Z = r._Z ∧ ExtraKept r (loaded d e v r) := by
  unfold loaded IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
  by_cases hd : d.toNat = 31 <;> by_cases he : e.toNat = 31 <;>
    simp [hd, he, ExtraKept]

theorem write_gpr (d : BitVec 5) (v : BitVec 64) (r : Regs) :
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d v r).gpr = r.gpr.setIfInBounds d.toNat v := by
  unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
  split
  · rename_i h
    simp [h, Vector.setIfInBounds, Array.setIfInBounds]
  · rfl

theorem loaded_gpr (d e : BitVec 5)
    (lo hi : BitVec 32) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 32 * 8)) (r : Regs)
    (hbe : IsaWitness.Forms.Impl.LdstKit.bigEnd r = false)
    (hv : v = (BitVec.append hi lo).cast (by decide)) :
    (loaded d e v r).gpr =
      (r.gpr.setIfInBounds d.toNat (Sail.BitVec.zeroExtend lo 64)).setIfInBounds
        e.toNat (Sail.BitVec.zeroExtend hi 64) := by
  have hh : IsaWitness.Forms.Impl.LdstKit.halves 32 false (Sail.BitVec.castWidth v) = (lo, hi) := by
    subst hv
    exact Prod.ext
      (show BitVec.extractLsb 31 0 (hi +++ lo) = lo from BitVec.extractLsb'_append_eq_right)
      (show BitVec.extractLsb 63 32 (hi +++ lo) = hi from BitVec.extractLsb'_append_eq_left)
  unfold loaded
  simp only [hbe, hh, write_gpr]
  rfl

/-- This is about the program for registers that do not overlap. For the instruction, the caller still shows that the two loaded registers differ, and that
neither is the address register unless that is SP. -/
theorem pairLoadW_run (Rn Rt Rt2 : BitVec 5) (off : BitVec 64) (post tc : Bool)
    (s : State) (hsp : Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad s.regs = false)
    (hlse : featureAt s.regs .FEAT_LSE2 = true)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 32 * 8) → State → State → Prop)
    (hcall : ∀ (st : State) (D : AccessDescriptor), st.regs = s.regs → st.mem = s.mem →
      ∃ v t, (Call.mem (Mem.Call.readP (if !post then baseVal Rn s.regs + off else baseVal Rn s.regs)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 32)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tc D s.regs) true)).run st =
          .ok v t ∧ P v st t) :
    ∃ st v t1 t, st.regs = s.regs ∧ st.mem = s.mem ∧ P v st t1 ∧
      (IsaWitness.Forms.Impl.LdstKit.pairLoadProg 32 false Rn Rt Rt2 off post true false false
          tc).run s =
        .ok () t ∧ t.mem = t1.mem ∧ t.regs = stpRegs Rn true (baseVal Rn s.regs + off) (loaded Rt Rt2 v t1.regs) := by
  obtain ⟨s1, h1, r1, m1⟩ := run_bump 4456 s
  obtain ⟨s2, h2, r2, m2⟩ := run_bump 4457 s1
  obtain ⟨s3, h3, r3, m3⟩ := run_bump 4458 s2
  obtain ⟨D, s4, h4, r4, m4⟩ := run_choose 769 _ hpure s3
  obtain ⟨s5, h5, r5, m5⟩ := run_skip IsaWitness.Forms.Impl.Mem.accSites s4
  have e5 : s5.regs = s.regs := by rw [r5, r4, r3, r2, r1]
  have f5 : s5.mem = s.mem := by rw [m5, m4, m3, m2, m1]
  obtain ⟨s5', h5', r5', m5'⟩ := IsaWitness.Release.Export.KitLdpPost.run_baseProg Rn s5 (fun h => by rw [e5]; exact hsp h)
  obtain ⟨v, t1, hc, hP⟩ := hcall s5' D (r5'.trans e5) (m5'.trans f5)
  obtain ⟨s6, h6, r6, m6⟩ := run_bump 739 t1
  obtain ⟨s7, h7, r7, m7⟩ := run_skip IsaWitness.Forms.Impl.LdstKit.regime0Sites s6
  obtain ⟨s8, h8, r8, m8⟩ := run_bump 667 s7
  have e8 : s8.regs = t1.regs := by rw [r8, r7, r6]
  have f8 : s8.mem = t1.mem := by rw [m8, m7, m6]
  refine ⟨s5', v, t1, { s8 with regs := stpRegs Rn true (baseVal Rn s.regs + off) (loaded Rt Rt2 v t1.regs) }, r5'.trans e5, m5'.trans f5,
    hP, ?_, f8, rfl⟩
  unfold IsaWitness.Forms.Impl.LdstKit.pairLoadProg
  rw [h1, h2, h3]
  unfold IsaWitness.Forms.Impl.Mem.accGPRProg
  rw [h4, h5, run_peek, h5', run_test]
  have hl : (featureAt s5'.regs .FEAT_LSE2 && !false) = true := by rw [r5', e5, hlse]; rfl
  rw [ite_eq_left_of_eq_true _ _ (eq_true hl)]
  rw [run_call _ _ _ v t1 (by rw [e5]; exact hc)]
  unfold IsaWitness.Forms.Impl.LdstKit.bigEndProg
  rw [(h6 _), (h7 _), (h8 _), run_peek, e8]
  unfold IsaWitness.Forms.Impl.LdstKit.setPair IsaWitness.Forms.Impl.LdstKit.setX
  rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true),
      run_setRegs, run_setRegs, writeBack]
  dsimp only
  rw [e8, e5]
  rfl

/-- A load to register 31 discards that half. -/
theorem pair_gpr (d e : BitVec 5) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8))
    (r : Regs) (be : IsaWitness.Forms.Impl.LdstKit.bigEnd r = false) :
    (pairRegs d e v r).gpr =
      (r.gpr.setIfInBounds d.toNat (v.extractLsb' 0 64)).setIfInBounds e.toNat (v.extractLsb' 64 64) := by
  have val (w : BitVec 64) : IsaWitness.Forms.Impl.LdstKit.pval false w = w := by
    simp [IsaWitness.Forms.Impl.LdstKit.pval, IsaWitness.ModelIface.SailEq.zeroExtend_eq]
  have hh : IsaWitness.Forms.Impl.LdstKit.halves 64 false (Sail.BitVec.castWidth v) =
      (v.extractLsb' 0 64, v.extractLsb' 64 64) := by rfl
  unfold pairRegs
  simp only [be, hh, val]
  split <;> simp [IsaWitness.Forms.Impl.LdstKit.speGPR, write_gpr]

/-- One 8-byte write, followed by writeback. The pre-index case is public. -/
theorem storeW_run (Rn Rt Rt2 : BitVec 5) (off : BitVec 64) (post tc : Bool)
    (s : State) (hsp : Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad s.regs = false)
    (hlse : featureAt s.regs .FEAT_LSE2 = true)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : State → State → Prop)
    (hcall : ∀ (st : State) (D : AccessDescriptor), st.regs = s.regs → st.mem = s.mem →
      ∃ t, (Call.mem (Mem.Call.writeP (if !post then baseVal Rn s.regs + off else baseVal Rn s.regs)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 32)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false tc D s.regs) true
        (stpDataW Rt Rt2 s.regs))).run st = .ok () t ∧ P st t) :
    ∃ st t1 t, st.regs = s.regs ∧ st.mem = s.mem ∧ P st t1 ∧
      (IsaWitness.Forms.Impl.LdstKit.pairStoreProg 32 Rn Rt Rt2 off post true false false tc).run s =
        .ok () t ∧ t.mem = t1.mem ∧ t.regs = stpRegs Rn true (baseVal Rn s.regs + off) t1.regs := by
  cases post
  · exact pairStoreW_run Rn Rt Rt2 off true tc s hsp hlse hpure P hcall
  obtain ⟨s1, h1, r1, m1⟩ := run_bump 4456 s
  obtain ⟨s2, h2, r2, m2⟩ := run_bump 4457 s1
  obtain ⟨s3, h3, r3, m3⟩ := run_bump 4458 s2
  obtain ⟨D, s4, h4, r4, m4⟩ := run_choose 769 _ hpure s3
  obtain ⟨s5, h5, r5, m5⟩ := run_skip IsaWitness.Forms.Impl.Mem.accSites s4
  have e5 : s5.regs = s.regs := by rw [r5, r4, r3, r2, r1]
  have f5 : s5.mem = s.mem := by rw [m5, m4, m3, m2, m1]
  obtain ⟨s5', h5', r5', m5'⟩ := IsaWitness.Release.Export.KitLdpPost.run_baseProg Rn s5 (fun h => by rw [e5]; exact hsp h)
  obtain ⟨s6, h6, r6, m6⟩ := run_bump 4459 s5'
  obtain ⟨s7, h7, r7, m7⟩ := run_bump 739 s6
  obtain ⟨s8, h8, r8, m8⟩ := run_skip IsaWitness.Forms.Impl.LdstKit.regime0Sites s7
  obtain ⟨s9, h9, r9, m9⟩ := run_bump 667 s8
  have e9 : s9.regs = s.regs := by rw [r9, r8, r7, r6, r5', e5]
  have f9 : s9.mem = s.mem := by rw [m9, m8, m7, m6, m5', f5]
  obtain ⟨t, hc, hP⟩ := hcall s9 D e9 f9
  refine ⟨s9, t, { t with regs := stpRegs Rn true (baseVal Rn s.regs + off) t.regs }, e9, f9, hP, ?_, rfl, rfl⟩
  unfold IsaWitness.Forms.Impl.LdstKit.pairStoreProg
  rw [h1, h2, h3]
  unfold IsaWitness.Forms.Impl.Mem.accGPRProg
  rw [h4, h5, run_peek, h5']
  unfold IsaWitness.Forms.Impl.LdstKit.storeDataProg
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [run_peek, run_peek, run_test, r5', e5, hlse, ite_eq_left rfl, h6]
  unfold IsaWitness.Forms.Impl.LdstKit.bigEndProg
  rw [(h7 _), (h8 _), (h9 _), run_peek, e9, run_call _ _ _ () t hc, writeBack]
end IsaWitness.Release.Export.TwoRunPairMoved
end
