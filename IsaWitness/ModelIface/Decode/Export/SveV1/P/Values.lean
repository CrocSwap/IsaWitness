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

theorem cntbMemory (imm : BitVec 4) (pat rd : BitVec 5) (s z : State)
    (run : (SveCntb.finish imm pat rd).run s = .ok () z) : z.mem = s.mem := by
  cases mode : streaming s.regs <;>
    simp only [SveCntb.finish, testRegs, hProg.run_test, mode, Bool.false_eq_true, ite_false,
      ite_true, hLen.lengthSetup_run, hGprRes.run] at run <;>
    cases run <;>
    exact (GateFrame.bumps _ _).2.1.trans (GateFrame.bumps _ s).2.1

theorem dupValue (d : Fin 32) (vl w : Nat) (rn : BitVec 5) (s z : State)
    (run : (Dup.finish d vl w rn).run s = .ok () z) :
    z.mem = s.mem ∧ ∃ (init : BitVec vl) (zero : Bool),
      let v := Fill.fill (Sail.Int.toNatChecked (Int.ediv vl w))
        (fun _ => Dup.element w (Dup.operand rn s.regs)) init
      z.regs._Z[d] = SimdReg.updatedZValue s.regs._Z[d] v vl zero := by
  obtain ⟨init, took⟩ := hDraw.undef_pure (.bits vl) trivial (nextLabel 5407 (bumpState 5406 s))
    (bumpState 5407 (bumpState 5406 s))
  let a := bumpState 5407 (bumpState 5406 s)
  let t := BtiStep.bumpsState (lengthSites (streaming a.regs) a.regs) a
  have frame : GateFrame a t := GateFrame.bumps _ _
  let v := Fill.fill (Sail.Int.toNatChecked (Int.ediv vl w))
    (fun _ => Dup.element w (Dup.operand rn s.regs)) init
  have wr : (SimdReg.store d (fun _ => v) vl).run t = .ok () z := by
    simp only [Dup.finish, hProg.run_bump, hProg.run_peek, hProg.run_choose, took] at run
    change (Write.writeZ d v).run a = _ at run
    cases hs : streaming a.regs <;>
      simpa only [Write.writeZ, testRegs, hProg.run_test, hs, ite_true, Bool.false_eq_true,
        ite_false, hLen.lengthSetup_run, t] using run
  obtain ⟨zero, choose⟩ := hDraw.undef_pure .bool trivial (nextLabel 514 t) (bumpState 514 t)
  simp only [SimdReg.store, SimdReg.storeWith, hProg.run_choose, choose] at wr
  cases wr
  refine ⟨frame.2.1, init, zero, ?_⟩
  change (t.regs._Z.set d (SimdReg.updatedZValue t.regs._Z[d] v vl zero))[d.val] = _
  rw [Vector.getElem_set_self, frame.1]
  rfl

def PredicateWrite {n : Nat} (pd : Fin 16) (v : BitVec n) (s z : State) : Prop :=
  let c := BtiStep.bumpsState (lengthSites (streaming s.regs) s.regs) s
  ∃ zero, Undef.bool.run (nextLabel 514 c) (bumpState 514 c) = .ok zero (bumpState 514 c) ∧
    z.regs = Write.updateP pd (Write.predicateValue s.regs._P[pd] v zero) s.regs

theorem predicateWrite {n : Nat} (pd : Fin 16) (v : BitVec n) (s z : State)
    (ok : (Write.writeP pd v).run s = .ok () z) : z.mem = s.mem ∧ PredicateWrite pd v s z := by
  let c := BtiStep.bumpsState (lengthSites (streaming s.regs) s.regs) s
  have frame : GateFrame s c := GateFrame.bumps _ _
  have run : (Write.storeP pd v).run c = .ok () z := by
    cases hs : streaming s.regs <;>
      simpa only [Write.writeP, testRegs, hProg.run_test, hs, ite_true, Bool.false_eq_true,
        ite_false, hLen.lengthSetup_run, c] using ok
  obtain ⟨zero, pick⟩ := hDraw.undef_pure .bool trivial (nextLabel 514 c) (bumpState 514 c)
  rw [Write.storeP, hProg.run_choose, pick] at run
  cases run
  refine ⟨frame.2.1, zero, pick, ?_⟩
  rw [← frame.1]
  rfl

def PatternWrite (pd : Fin 16) (vl width : Nat) (pat : BitVec 5) (s z : State) : Prop :=
  let k := lengthSites (streaming s.regs) s.regs
  let a := bumpState 1743 (BtiStep.bumpsState k s)
  let b := bumpState 5414 a
  let n := Sail.Int.toNatChecked (Int.ediv vl 8)
  let lanes := Sail.Int.toNatChecked (Int.ediv vl width)
  let size := Sail.Int.toNatChecked (Int.ediv width 8)
  let count := SveCntb.elementsFor (Int.ediv vl width) pat
  ∃ (init : BitVec n), (Undef.bits n).run (nextLabel 5414 a) b = .ok init b ∧
    PredicateWrite pd (Fill.fill lanes (Ptrue.pbit size count) init) b z

theorem ptrueValue (pd : Fin 16) (vl width : Nat) (pat : BitVec 5) (s z : State)
    (ok : (Ptrue.finish pd vl width pat).run s = .ok () z) :
    z.mem = s.mem ∧ PatternWrite pd vl width pat s z := by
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
  rw [first, Ptrue.generate, hProg.run_choose, hi] at ok
  have wr := predicateWrite pd (Fill.fill lanes (Ptrue.pbit size count) init) b z ok
  exact ⟨wr.1.trans (GateFrame.bumps k s).2.1, init, hi, wr.2⟩

def CompareWrite (pd : Fin 16) (vl w r : Nat) (rn rm : BitVec 5) (s z : State) : Prop :=
  let n := Sail.Int.toNatChecked (Int.ediv vl 8)
  let lanes := Sail.Int.toNatChecked (Int.ediv vl w)
  let size := Sail.Int.toNatChecked (Int.ediv w 8)
  let a := bumpState 5232 s
  let b := skipState (List.replicate lanes 5233) a
  ∃ (init : BitVec n),
    let v := Whilelo.generate lanes size (Whilelo.operand r rn s.regs)
      (Whilelo.operand r rm s.regs) init
    let nz := Whilelo.flags (Sail.BitVec.castWidth (Ones (n := n))) v w
    (Undef.bits n).run (nextLabel 5232 s) a = .ok init a ∧
      PredicateWrite pd v {b with regs := IntKit.setNZCV nz b.regs} z

theorem whileloValue (pd : Fin 16) (vl w r : Nat) (rn rm : BitVec 5) (s z : State)
    (ok : (Whilelo.finish pd vl w r rn rm).run s = .ok () z) :
    z.mem = s.mem ∧ CompareWrite pd vl w r rn rm s z := by
  let n := Sail.Int.toNatChecked (Int.ediv vl 8)
  let lanes := Sail.Int.toNatChecked (Int.ediv vl w)
  let size := Sail.Int.toNatChecked (Int.ediv w 8)
  let a := bumpState 5232 s
  let ks := List.replicate lanes 5233
  let b := skipState ks a
  obtain ⟨init,hi⟩ := hDraw.undef_pure (.bits n) trivial (nextLabel 5232 s) a
  let v := Whilelo.generate lanes size (Whilelo.operand r rn s.regs) (Whilelo.operand r rm
      s.regs) init
  rw [Whilelo.finish, hProg.run_peek, hProg.run_peek, hProg.run_choose, hi] at ok
  change (Prog.skip (fun _ => ks) (Whilelo.commit pd w v)).run a = _ at ok
  rw [hProg.run_skip] at ok
  let nz := Whilelo.flags (Sail.BitVec.castWidth (Ones (n := n))) v w
  have wr := predicateWrite pd v {b with regs := IntKit.setNZCV nz b.regs} z ok
  exact ⟨wr.1.trans (GateFrame.bumps ks a).2.1, init, hi, wr.2⟩

def CompareResult (pd : Fin 16) (vl w r : Nat) (rn rm : BitVec 5) (s z : State) : Prop :=
  let n := Sail.Int.toNatChecked (Int.ediv vl 8)
  let lanes := Sail.Int.toNatChecked (Int.ediv vl w)
  let size := Sail.Int.toNatChecked (Int.ediv w 8)
  ∃ (init : BitVec n) (zero : Bool),
    let v := Whilelo.generate lanes size (Whilelo.operand r rn s.regs)
      (Whilelo.operand r rm s.regs) init
    let nz := Whilelo.flags (Sail.BitVec.castWidth (Ones (n := n))) v w
    let ps := (IntKit.setNZCV nz s.regs).PSTATE
    z.regs._P = s.regs._P.set pd (Write.predicateValue s.regs._P[pd] v zero) ∧
      z.regs.PSTATE.N = ps.N ∧ z.regs.PSTATE.Z = ps.Z ∧
      z.regs.PSTATE.C = ps.C ∧ z.regs.PSTATE.V = ps.V

theorem compareResult [hBti : IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
    {pd : Fin 16} {vl w r : Nat} {rn rm : BitVec 5} {s z x u : State}
    (write : CompareWrite pd vl w r rn rm x u)
    (gp : x.regs.gpr = s.regs.gpr) (before : x.regs._P = s.regs._P)
    (after : z.regs._P = u.regs._P)
    (hn : z.regs.PSTATE.N = u.regs.PSTATE.N) (hz : z.regs.PSTATE.Z = u.regs.PSTATE.Z)
    (hc : z.regs.PSTATE.C = u.regs.PSTATE.C) (hv : z.regs.PSTATE.V = u.regs.PSTATE.V) :
    CompareResult pd vl w r rn rm s z := by
  obtain ⟨init, _, zero, _, regs⟩ := write
  let lanes := Sail.Int.toNatChecked (Int.ediv vl w)
  let ks := List.replicate lanes 5233
  have bump : (skipState ks (bumpState 5232 x)).regs = x.regs :=
    hBti.bumpsState_regs ks (bumpState 5232 x)
  have operand (i : BitVec 5) : Whilelo.operand r i x.regs = Whilelo.operand r i s.regs := by
    unfold Whilelo.operand
    rw [gp]
  refine ⟨init, zero, ?_⟩
  rw [after, hn, hz, hc, hv, regs]
  dsimp only [ks, lanes] at bump
  simp only [Write.updateP, IntKit.setNZCV, operand, bump, before, and_self]

end IsaWitness.Std.SveV1.Finish
