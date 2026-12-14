/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.Finish
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.AccessPath
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
namespace IsaWitness.Std.SveV1.WhileloBits
open Whilelo
open SimdAccess SimdLength
open IsaWitness.ModelIface.Decode.FormsStep
variable [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
variable [hGpr : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
variable [hReg : IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
variable [hRun : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
variable [hSimd : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hAe : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hEnd : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hBti : IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hTrap : IsaWitness.ModelIface.ModelFacts.Kit.SveAccess.Trap.Facts]
variable [hLen : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts]
variable [hGprRes : IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts]
variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]

variable [hProg : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]

theorem put_bit {n : Nat} (a : BitVec n) (b : BitVec 1) (i j : Nat)
    (hj : j < n) :
    (Fill.put i b a).getLsbD j = if j = i then b.getLsbD 0 else a.getLsbD j := by
  have aux (hi lo : Nat) (hh : hi = i) (hl : lo = i) :
      Sail.BitVec.castWidth (Sail.BitVec.updateSubrange a hi lo (Sail.BitVec.castWidth b)) =
        Sail.BitVec.updateSubrange' a i 1 b := by
    subst hi lo
    unfold Sail.BitVec.updateSubrange
    generalize heq : i - i + 1 = len
    have hl : len = 1 := by omega
    clear heq
    subst len
    simp [Sail.BitVec.castWidth]
  unfold Fill.put
  rw [aux _ _ (by simp [Sail.Int.toNatChecked]) (by simp [Sail.Int.toNatChecked])]
  unfold Sail.BitVec.updateSubrange'
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,hj,decide_true,Bool.true_and]
  rcases Nat.lt_trichotomy j i with h | rfl | h
  · simp [h,Nat.ne_of_lt h]
  · simp [Nat.zero_lt_of_lt hj]
  · have hb : b.getLsbD (j - i) = false := by
      apply BitVec.getLsbD_of_ge; omega
    simp [hb,show ¬ j - i < 1 by omega,Nat.ne_of_gt h]
private theorem loop {n : Nat} (lhs rhs : BitVec 64) (seed : BitVec n) (k : Nat) :
    let acc := (List.range' 0 k).foldl (fun b i => step 1 rhs i b) (true,lhs,seed)
    (acc.1 = true → acc.2.1.toNat = lhs.toNat + k) ∧
    (lhs.toNat + k < rhs.toNat → acc.1 = true) ∧
    ∀ j, j < k → j < n → acc.2.2.getLsbD j = decide (lhs.toNat + j < rhs.toNat) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range'_1_concat,List.foldl_append,Nat.zero_add]
    let acc := (List.range' 0 k).foldl (fun b i => step 1 rhs i b) (true,lhs,seed)
    let active := acc.1 && ((acc.2.1.toNat : Int) <b (rhs.toNat : Int))
    have act : active = true ↔ lhs.toNat + k < rhs.toNat := by
      change (acc.1 && decide ((acc.2.1.toNat : Int) < (rhs.toNat : Int))) = true ↔ _
      rw [Bool.and_eq_true,decide_eq_true_eq,Int.ofNat_lt]
      constructor
      · rintro ⟨h,lt⟩
        exact (ih.1 h) ▸ lt
      · intro lt
        exact ⟨ih.2.1 lt,by rw [show acc.2.1.toNat = _ from ih.1 (ih.2.1 lt)]; exact lt⟩
    refine ⟨?_,?_,?_⟩
    · intro yes
      change (acc.2.1 + 1#64).toNat = _
      rw [BitVec.toNat_add,show acc.2.1.toNat = _ from ih.1 (ih.2.1 (act.mp yes))]
      have lt := act.mp yes
      have bound := rhs.isLt
      change (lhs.toNat + k + 1) % 2^64 = _
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · intro lt
      exact act.mpr (by omega)
    · intro j small hj
      change (Fill.put k (if active then 1#1 else 0#1) acc.2.2).getLsbD j = _
      rw [put_bit _ _ _ _ hj]
      by_cases eq : j = k
      · subst j
        rw [ite_eq_left rfl]
        split
        · exact (decide_eq_true (act.mp ‹_›)).symm
        · exact (decide_eq_false (mt act.mpr ‹_›)).symm
      · rw [ite_eq_right eq]
        exact ih.2.2 j (by omega) hj

theorem generate_compare {n : Nat} (lhs rhs : BitVec 64) (seed : BitVec n)
    (j : Nat) (hj : j < n) :
    (generate n 1 lhs rhs seed).getLsbD j = decide (lhs.toNat + j < rhs.toNat) :=
  (loop lhs rhs seed n).2.2 j hj hj

private theorem predicate_low {n : Nat} (old : BitVec 256) (v : BitVec n) (b : Bool) (j : Nat)
    (hj : j < n) (bound : j < 256) :
    (Write.predicateValue old v b).getLsbD j = v.getLsbD j := by
  cases b
  · have aux (hi : Nat) (h : hi + 1 = n) :
        (Sail.BitVec.castWidth (Sail.BitVec.updateSubrange old hi 0
          (Sail.BitVec.castWidth v)) : BitVec 256) = Sail.BitVec.updateSubrange' old 0 n v := by
      subst n
      simp [Sail.BitVec.updateSubrange,Sail.BitVec.castWidth]
    have h : Sail.Int.toNatChecked ((n : Int) - 1) + 1 = n := by
      unfold Sail.Int.toNatChecked
      split <;> omega
    change (Sail.BitVec.castWidth (Sail.BitVec.updateSubrange old
      (Sail.Int.toNatChecked ((n : Int) - 1)) 0
      (Sail.BitVec.castWidth v)) : BitVec 256).getLsbD j = _
    rw [aux _ h]
    simp [Sail.BitVec.updateSubrange',bound,hj]
  · simp [Write.predicateValue,bound]

theorem write_low {n : Nat} (pd : Fin 16) (v : BitVec n) (s t : State)
    (ran : (Write.writeP pd v).run s = .ok () t) :
    (∃ value, t.regs = Write.updateP pd value s.regs) ∧ t.mem = s.mem ∧ t.tags = s.tags ∧
    ∀ j : Nat, j < n → j < 256 → t.regs._P[pd].getLsbD j = v.getLsbD j := by
  let a := BtiStep.bumpsState (lengthSites (streaming s.regs) s.regs) s
  have first : (Write.writeP pd v).run s = (Write.storeP pd v).run a := by
    cases hs : streaming s.regs <;>
      simp only [Write.writeP,testRegs,hProg.run_test,hs,ite_true,Bool.false_eq_true,ite_false,
        hLen.lengthSetup_run,a]
  rw [first, Write.storeP, hProg.run_choose] at ran
  obtain ⟨z,hz⟩ := hDraw.undef_pure .bool trivial (nextLabel 514 a) (bumpState 514 a)
  rw [hz] at ran
  have value : t.regs = Write.updateP pd (Write.predicateValue a.regs._P[pd] v z) a.regs := by
    cases ran
    rfl
  have ar : a.regs = s.regs := hBti.bumpsState_regs _ _
  refine ⟨⟨_,value.trans (congrArg (Write.updateP pd _) ar)⟩,?_,?_,?_⟩
  · cases ran; exact (GateFrame.bumps (lengthSites (streaming s.regs) s.regs) s).2.1
  · cases ran; exact (GateFrame.bumps (lengthSites (streaming s.regs) s.regs) s).2.2.1
  intro j hj bound
  rw [value]
  simpa [Write.updateP] using predicate_low a.regs._P[pd] v z j hj bound

theorem finish_compare (pd : Fin 16) (vl : Nat) (rn rm : BitVec 5) (s t : State)
    (ran : (finish pd vl 8 64 rn rm).run s = .ok () t) :
    (∃ value, t.regs = Write.updateP pd value (IntKit.setNZCV
      (flags (Sail.BitVec.castWidth (Ones (n := vl / 8)))
        (generate (vl / 8) 1 (operand 64 rn s.regs) (operand 64 rm s.regs)
          (0 : BitVec (vl / 8))) 8) s.regs)) ∧
    t.mem = s.mem ∧ t.tags = s.tags ∧
    ∀ j : Nat, j < vl / 8 → j < 256 →
      t.regs._P[pd].getLsbD j =
        decide ((operand 64 rn s.regs).toNat + j < (operand 64 rm s.regs).toNat) := by
  let n := Sail.Int.toNatChecked (Int.ediv vl 8)
  let a := bumpState 5232 s
  let ks := List.replicate n 5233
  let b := skipState ks a
  obtain ⟨init,hi⟩ := hDraw.undef_pure (.bits n) trivial (nextLabel 5232 s) a
  let v := generate n 1 (operand 64 rn s.regs) (operand 64 rm s.regs) init
  rw [finish,hProg.run_peek,hProg.run_peek,hProg.run_choose,hi] at ran
  change (Prog.skip (fun _ => ks) (commit pd 8 v)).run a = .ok () t at ran
  rw [hProg.run_skip,commit,hProg.run_setRegs] at ran
  let nz := flags (Sail.BitVec.castWidth (Ones (n := n))) v 8
  obtain ⟨⟨value,regs⟩,mem,tags,low⟩ := write_low pd v
    {b with regs := IntKit.setNZCV nz b.regs} t ran
  have br : b.regs = s.regs := hBti.bumpsState_regs ks a
  have len : n = vl / 8 := by
    change Sail.Int.toNatChecked ((vl : Int) / 8) = _
    rw [show (vl : Int) / 8 = ((vl / 8 : Nat) : Int) by exact (Int.natCast_ediv vl 8).symm]
    have cast (x : Nat) : Sail.Int.toNatChecked (x : Int) = x := by simp [Sail.Int.toNatChecked]
    exact cast _
  have flagEq : nz = flags (Sail.BitVec.castWidth (Ones (n := vl / 8)))
      (generate (vl / 8) 1 (operand 64 rn s.regs) (operand 64 rm s.regs)
          (0 : BitVec (vl / 8))) 8 := by
    rw [← len]
    have clean : v = generate n 1 (operand 64 rn s.regs) (operand 64 rm s.regs) (0 : BitVec n) := by
      apply BitVec.eq_of_getLsbD_eq
      intro j below
      exact (generate_compare _ _ init j below).trans (generate_compare _ _ _ j below).symm
    unfold nz
    rw [clean]
  refine ⟨⟨value,?_⟩,mem.trans (GateFrame.bumps ks a).2.1,
    tags.trans (GateFrame.bumps ks a).2.2.1,?_⟩
  · change t.regs = Write.updateP pd value (IntKit.setNZCV nz b.regs) at regs
    rw [br,flagEq] at regs
    exact regs
  intro j hj small
  have below : j < n := len.symm ▸ hj
  exact (low j below small).trans (generate_compare _ _ _ _ below)

theorem cntbTags (imm : BitVec 4) (pat rd : BitVec 5) (s z : State)
    (run : (SveCntb.finish imm pat rd).run s = .ok () z) : z.tags = s.tags := by
  cases mode : streaming s.regs <;>
    simp only [SveCntb.finish, testRegs, hProg.run_test, mode, Bool.false_eq_true, ite_false,
      ite_true, hLen.lengthSetup_run, hGprRes.run] at run <;>
    cases run <;>
    exact (GateFrame.bumps _ _).2.2.1.trans (GateFrame.bumps _ s).2.2.1

def byteFlags (n : Nat) (rn rm : BitVec 5) (r : Regs) : BitVec 4 :=
  flags (Sail.BitVec.castWidth (Ones (n := n)))
    (generate n 1 (operand 64 rn r) (operand 64 rm r) (0 : BitVec n)) 8

end IsaWitness.Std.SveV1.WhileloBits
