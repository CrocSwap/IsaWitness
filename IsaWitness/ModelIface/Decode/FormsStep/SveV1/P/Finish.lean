/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.Ptrue
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.Whilelo
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.Dup

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
namespace IsaWitness.Std.SveV1.Finish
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

theorem cntb_finish_returns (imm4 : BitVec 4) (pattern rd : BitVec 5) (s : State) :
    ∃ t, (SveCntb.finish imm4 pattern rd).run s = .ok () t ∧
      t.regs = Forms.AddSubShift.writeX64 rd (SveCntb.countValue imm4 pattern s.regs) s.regs := by
  let stream := streaming s.regs
  let after := BtiStep.bumpsState [1743] (BtiStep.bumpsState (lengthSites stream s.regs) s)
  have same : after.regs = s.regs := (hBti.bumpsState_regs _ _).trans (hBti.bumpsState_regs _ _)
  let value := SveCntb.countValue imm4 pattern after.regs
  let final := {after with regs := Forms.AddSubShift.writeX64 rd value after.regs}
  refine ⟨final, ?_, by simp only [final, value, same]⟩
  cases mode : streaming s.regs <;>
    simp only [SveCntb.finish, testRegs, hProg.run_test, mode, Bool.false_eq_true, ite_false,
      ite_true,
      hLen.lengthSetup_run, hGprRes.run, stream, after, value, final, hBti.bumpsState_regs]

private theorem write_returns {n : Nat} (d : Fin 32) (v : BitVec n) (s : State) :
    ∃ t u, (Write.writeZ d v).run s = .ok () t ∧
      t.regs = SimdReg.updateZ d u s.regs := by
  have store (q : State) (hr : q.regs = s.regs) :
      ∃ t u, (SimdReg.store d (fun _ => v) n).run q = .ok () t ∧
        t.regs = SimdReg.updateZ d u s.regs := by
    obtain ⟨z, took⟩ := hDraw.undef_pure .bool trivial (nextLabel 514 q) (bumpState 514 q)
    simp only [SimdReg.store, SimdReg.storeWith, hProg.run_choose, took]
    rw [← hr]
    exact ⟨_, _, rfl, rfl⟩
  simp only [Write.writeZ, testRegs, hProg.run_test]
  split <;> rw [hLen.lengthSetup_run] <;> exact store _ (hBti.bumpsState_regs _ _)

theorem dup_finish_returns (d : Fin 32) (vl w : Nat) (rn : BitVec 5) (s : State) :
    ∃ t u, (Dup.finish d vl w rn).run s = .ok () t ∧ t.regs = SimdReg.updateZ d u s.regs := by
  obtain ⟨init, took⟩ := hDraw.undef_pure (.bits vl) trivial (nextLabel 5407 (bumpState 5406 s))
    (bumpState 5407 (bumpState 5406 s))
  simp only [Dup.finish, hProg.run_bump, hProg.run_peek, hProg.run_choose, took]
  exact write_returns _ _ _

theorem writeP_returns {n : Nat} (pd : Fin 16) (v : BitVec n) (s : State) :
    ∃ (t : State) (value : BitVec 256), (Write.writeP pd v).run s = .ok () t ∧
      t.regs = Write.updateP pd value s.regs := by
  let a := BtiStep.bumpsState (lengthSites (streaming s.regs) s.regs) s
  have first : (Write.writeP pd v).run s = (Write.storeP pd v).run a := by
    cases hs : streaming s.regs <;>
      simp only [Write.writeP,testRegs,hProg.run_test,hs,ite_true,Bool.false_eq_true,ite_false,
        hLen.lengthSetup_run,a]
  rw [first, Write.storeP, hProg.run_choose]
  obtain ⟨z,hz⟩ := hDraw.undef_pure .bool trivial (nextLabel 514 a) (bumpState 514 a)
  rw [hz]
  have ar : a.regs = s.regs := hBti.bumpsState_regs _ _
  refine ⟨_,Write.predicateValue a.regs._P[pd] v z,rfl,?_⟩
  exact congrArg (Write.updateP pd _) ar

theorem ptrue_finish_returns (pd : Fin 16) (vl width : Nat) (pat : BitVec 5) (s : State) :
    ∃ (t : State) (value : BitVec 256), (Ptrue.finish pd vl width pat).run s = .ok () t ∧
      t.regs = Write.updateP pd value s.regs ∧ t.regs.Branchtypetaken = s.regs.Branchtypetaken ∧
      t.regs.BTypeNext = s.regs.BTypeNext ∧ t.regs.PSTATE = s.regs.PSTATE := by
  let k := lengthSites (streaming s.regs) s.regs
  let a := bumpState 1743 (BtiStep.bumpsState k s)
  let b := bumpState 5414 a
  let n := Sail.Int.toNatChecked (Int.ediv vl 8)
  let lanes := Sail.Int.toNatChecked (Int.ediv vl width)
  let size := Sail.Int.toNatChecked (Int.ediv width 8)
  let count := SveCntb.elementsFor (Int.ediv vl width) pat
  obtain ⟨init,hi⟩ := hDraw.undef_pure (.bits n) trivial (nextLabel 5414 a) b
  have first : (Ptrue.finish pd vl width pat).run s = (Ptrue.generate pd n lanes size
      count).run a := by
    cases hs : streaming s.regs <;>
      simp only [Ptrue.finish,testRegs,hProg.run_test,hs,ite_true,Bool.false_eq_true,ite_false,
        hLen.lengthSetup_run,hProg.run_bump,a,k,n,lanes,size,count]
  obtain ⟨t,v,ok,regs⟩ := writeP_returns pd (Fill.fill lanes (Ptrue.pbit size count) init) b
  have br : b.regs = s.regs := hBti.bumpsState_regs k s
  rw [br] at regs
  refine ⟨t,v,?_,regs,?_⟩
  · rw [first,Ptrue.generate,hProg.run_choose,hi]
    exact ok
  · rw [regs]
    exact ⟨rfl,rfl,rfl⟩

private theorem whilelo_commit_returns {n : Nat} (pd : Fin 16) (width : Nat) (v : BitVec n) (s
    : State) :
    ∃ (t : State) (flags : BitVec 4) (value : BitVec 256),
      (Whilelo.commit pd width v).run s = .ok () t ∧
      t.regs = Write.updateP pd value (IntKit.setNZCV flags s.regs) := by
  let nzcv := Whilelo.flags (Sail.BitVec.castWidth (Ones (n := n))) v width
  obtain ⟨t,value,ok,regs⟩ := writeP_returns pd v {s with regs := IntKit.setNZCV nzcv s.regs}
  exact ⟨t,nzcv,value,ok,regs⟩

/-- Every WHILELO finish writes only NZCV and the destination predicate.
Both branch fields survive even for arbitrary vector length and operands. -/
theorem whilelo_finish_returns (pd : Fin 16) (vl w r : Nat) (rn rm : BitVec 5) (s : State) :
    ∃ (t : State) (flags : BitVec 4) (value : BitVec 256),
      (Whilelo.finish pd vl w r rn rm).run s = .ok () t ∧
      t.regs = Write.updateP pd value (IntKit.setNZCV flags s.regs) ∧
      t.regs.Branchtypetaken = s.regs.Branchtypetaken ∧ t.regs.BTypeNext = s.regs.BTypeNext := by
  let n := Sail.Int.toNatChecked (Int.ediv vl 8)
  let lanes := Sail.Int.toNatChecked (Int.ediv vl w)
  let size := Sail.Int.toNatChecked (Int.ediv w 8)
  let a := bumpState 5232 s
  let ks := List.replicate lanes 5233
  let b := skipState ks a
  obtain ⟨init,hi⟩ := hDraw.undef_pure (.bits n) trivial (nextLabel 5232 s) a
  let v := Whilelo.generate lanes size (Whilelo.operand r rn s.regs) (Whilelo.operand r rm
      s.regs) init
  obtain ⟨t,flags,value,ok,regs⟩ := whilelo_commit_returns pd w v b
  have br : b.regs = s.regs := hBti.bumpsState_regs ks a
  rw [br] at regs
  refine ⟨t,flags,value,?_,regs,?_⟩
  · rw [Whilelo.finish,hProg.run_peek,hProg.run_peek,hProg.run_choose,hi]
    change (Prog.skip (fun _ => ks) (Whilelo.commit pd w v)).run a = _
    rw [hProg.run_skip]
    exact ok
  · rw [regs]
    exact ⟨rfl,rfl⟩

end IsaWitness.Std.SveV1.Finish
