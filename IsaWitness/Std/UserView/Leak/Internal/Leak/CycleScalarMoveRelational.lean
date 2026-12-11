/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureFloatMoveControl
public import IsaWitness.Std.Forms.ScalarFP.Fmov
import all IsaWitness.Std.Kit.SimdVectorStore
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Forms.ScalarFP.Fmov
import all IsaWitness.Std.Forms.ScalarFP.Execution
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePure
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureProg
import all IsaWitness.Std.UserView.Leak.Internal.Leak.FormClass
import all IsaWitness.Std.UserView.Leak.Internal.Leak
import all IsaWitness.Std.Base.Schema
import all IsaWitness.Std.Kit.SimdControlFacts
import all IsaWitness.Std.Kit.SimdVectorEffects
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureVectorControl
public import IsaWitness.Std.Forms.ScalarFP.FmovGenForm
import all IsaWitness.Std.Forms.ScalarFP.FmovGenForm
import all IsaWitness.Std.Forms.ScalarFP.FmovGenValue
import all IsaWitness.Std.Forms.ScalarFP.Control
import all IsaWitness.Std.Forms.ScalarFP.SignValue

public section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength
open IsaWitness.Std.VectorEnable IsaWitness.Std.Forms.ScalarFP
set_option autoImplicit false

private theorem storeWith_read {α : Type} {out : Nat} (dst : Fin 32)
    (read : Regs → α) (value : α → Regs → BitVec out)
    (length : Regs → Int) (s : State) :
    (SimdReg.storeWith dst (fun t => value (read s.regs) t.regs) length).run s =
      (SimdReg.storeWith dst (fun t => value (read t.regs) t.regs) length).run s := by
  unfold SimdReg.storeWith
  simp only [Prog.run_choose]
  obtain ⟨b, draw⟩ := undef_pure .bool trivial (nextLabel 514 s) (bumpState 514 s)
  rw [draw]
  rfl

private theorem writeV_run_read {α : Type} {out : Nat} (dst : Fin 32)
    (read : Regs → α) (value : α → Regs → BitVec out) (s : State) :
    (SimdReg.writeV dst (value (read s.regs))).run s =
      (SimdReg.writeV dst (fun r => value (read r) r)).run s := by
  simp only [SimdReg.writeV, SimdAccess.testRegs, Prog.run_test]
  cases streaming s.regs <;>
    simp only [Bool.false_eq_true, ↓reduceIte, lengthSetup_run, askEnabled_run,
      BtiStep.bumpsState_regs]
  all_goals
    refine Eq.trans ?_ (storeWith_read dst read value _ _)
    rw [BtiStep.bumpsState_regs, BtiStep.bumpsState_regs]

private theorem checkFpen_run_congr {p q : Prog} (same : ∀ s, p.run s = q.run s) (s : State) :
    (checkFpen p).run s = (checkFpen q).run s := by
  have atEL3 (t : State) : (checkEL3 p).run t = (checkEL3 q).run t := by
    simp only [checkEL3, SimdAccess.testRegs, Prog.run_test, same]
  have cptr (t : State) : (checkCptr p).run t = (checkCptr q).run t := by
    simp only [checkCptr, askEL2_run, afterEL2Query]
    cases el2At t.regs <;>
      simp only [Bool.false_eq_true, ↓reduceIte, SimdAccess.testRegs, Prog.run_test,
        Prog.run_bump, atEL3]
  simp only [checkFpen, askHost_run]
  cases hostAt s.regs <;>
    simp only [Bool.false_eq_true, ↓reduceIte, SimdAccess.testRegs, Prog.run_test,
      Prog.run_bump, cptr]

theorem fmov_run_reads_into_write (fmt : Format) (d n : Fin 32) (s : State) :
    (Fmov.move fmt d n).run s =
      (checkFpen (SimdReg.writeV d fun r =>
        VectorLanes.insert (0#128) 0 fmt.bits (SimdReg.readV n fmt.bits r))).run s := by
  unfold Fmov.move
  apply checkFpen_run_congr
  intro state
  rw [Prog.run_peek]
  unfold finish
  exact writeV_run_read d (SimdReg.readV n fmt.bits) (fun v _ => VectorLanes.insert (0#128) 0 fmt.bits v) state


private theorem paired_test {test : State → Bool} {yes no : Prog}
    (hpublic : ∀ s1 s2, UserContentRegsEq s1.regs s2.regs → test s1 = test s2)
    (hyes : PurePublicStatePreserved yes) (hno : PurePublicStatePreserved no) :
    PurePublicStatePreserved (.test test yes no) := by
  refine PurePublicStatePreserved.intro ?_
  intro s1 s2 t1 t2 regs rest left right
  simp only [Prog.run_test] at left right
  rw [← hpublic s1 s2 regs] at right
  cases branch : test s1
  · simp only [branch, Bool.false_eq_true, ↓reduceIte] at left right
    exact hno s1 s2 t1 t2 regs rest left right
  · simp only [branch, ↓reduceIte] at left right
    exact hyes s1 s2 t1 t2 regs rest left right

private theorem paired_bump {site : Nat} {p : Prog} (paired : PurePublicStatePreserved p) :
    PurePublicStatePreserved (.bump site p) := by
  refine PurePublicStatePreserved.intro ?_
  intro s1 s2 t1 t2 regs rest left right
  obtain ⟨label, u1, u2, draw1, draw2, hregs, hrest⟩ :=
    occLabel_preserves_public site s1 s2 regs rest
  simp only [Prog.run, bind, EStateM.bind, draw1] at left
  simp only [Prog.run, bind, EStateM.bind, draw2] at right
  exact paired u1 u2 t1 t2 hregs hrest left right

private theorem paired_raise (err : State → exception) : PurePublicStatePreserved (.raise err) := by
  refine PurePublicStatePreserved.intro ?_
  intro s1 s2 t1 t2 _ _ left _
  rw [Prog.run_raise] at left
  cases left

private theorem paired_fpCheck {p : Prog} (publicBody : PublicControlProg p)
    (paired : PurePublicStatePreserved p) : PurePublicStatePreserved (checkFpen p) := by
  let Preserves (k : Prog) := PublicControlProg k → PurePublicStatePreserved k
  have closed : SimdControlFacts.ControlClosed Preserves := {
    test := fun hyes hno h => paired_test h.1 (hyes h.2.1) (hno h.2.2)
    bump := fun tail h => paired_bump (tail h) }
  have trap (el : BitVec 2) : Preserves (fpTrap el) := by
    intro _
    refine PurePublicStatePreserved.intro ?_
    intro s1 s2 t1 t2 _ _ left _
    obtain ⟨err, failed, h⟩ := (ae_fpTrap el).err s1
    rw [fpTrap_result, h] at left
    cases left
  exact SimdControlFacts.checkFpen closed (fun _ => paired) trap
    (fun _ => paired_raise _) (checkFpen_public publicBody)

private theorem writeVector_paired {width : Nat} (dst : Fin 32) (value : Regs → BitVec width) :
    PurePublicStatePreserved (SimdReg.writeV dst value) := by
  have closed : SimdControlFacts.ControlClosed Prog.Safe := ⟨Prog.Safe.test, Prog.Safe.bump⟩
  have effects : ProgramEffects [.z dst] [] [514] (SimdReg.writeV dst value) :=
    SimdReg.writeV_effects dst value List.mem_cons_self List.mem_cons_self
  have safe : (SimdReg.writeV dst value).Safe := by
    unfold SimdReg.writeV
    have store : ∀ enabled : Bool, (SimdReg.storeWith dst (fun s => value s.regs)
        (fun r => if enabled then lengthAt r else 128)).Safe := by
      intro enabled
      unfold SimdReg.storeWith
      exact .choose True.intro (fun _ => .setRegs .done)
    have enabled := SimdControlFacts.askEnabled closed store
    exact .test (SimdControlFacts.lengthSetup closed true enabled)
      (SimdControlFacts.lengthSetup closed false enabled)
  exact PurePublicStatePreserved.intro fun s1 s2 t1 t2 => prog_pure_publicStatePreserved _ [] effects.calls rfl (writeVector_public dst value) s1 s2 t1 t2 (ProgSafeOn.of_safe safe) (ProgSafeOn.of_safe safe)

private theorem fmovMove_paired (fmt : Format) (d n : Fin 32) :
    PurePublicStatePreserved (Fmov.move fmt d n) := by
  let value (r : Regs) := VectorLanes.insert (0#128) 0 fmt.bits (SimdReg.readV n fmt.bits r)
  have paired := paired_fpCheck (writeVector_public d value) (writeVector_paired d value)
  refine PurePublicStatePreserved.intro ?_
  intro s1 s2 t1 t2 regs rest left right
  rw [fmov_run_reads_into_write] at left right
  exact paired s1 s2 t1 t2 regs rest left right

private theorem paired_eod (bti : Bool) {p : Prog} (paired : PurePublicStatePreserved p) :
    PurePublicStatePreserved (EodCases.eodW bti p) := by
  cases bti
  · exact paired
  · have trap : PurePublicStatePreserved (EodCases.bteCall p) := by
      refine PurePublicStatePreserved.intro ?_
      intro s1 s2 t1 t2 _ _ left _
      simp only [EodCases.bteCall, Prog.run_call] at left
      cases outcome : (Call.exc (.branchTargetException (pcBits s1))).run s1 with
      | error err failed => rw [outcome] at left; cases left
      | ok a u =>
        have guard : isEntryGuardCall (Call.exc (.branchTargetException (pcBits s1))).kind = true := by
          change isEntryGuardCall .branchTargetException = true
          rfl
        exact False.elim (entryGuardCall_noOk _ guard s1 a u outcome)
    exact paired_test btiFault_eq_of_userContentRegsEq trap paired

private theorem paired_bumps (sites : List Nat) {p : Prog} (paired : PurePublicStatePreserved p) :
    PurePublicStatePreserved (BtiStep.bumps sites p) := by
  induction sites with
  | nil => exact paired
  | cons site sites ih => exact paired_bump ih

private theorem fmovBody_paired (bti : Bool) (x : Fmov.Fields) :
    PurePublicStatePreserved (Fmov.body bti x) := by
  have valid (fmt : Format) : PurePublicStatePreserved (Fmov.valid bti fmt x) :=
    paired_bumps _ (paired_eod bti (fmovMove_paired fmt _ _))
  have invalid : PurePublicStatePreserved (Fmov.invalid bti) := paired_eod bti (paired_raise _)
  unfold Fmov.body
  split
  · exact invalid
  · refine paired_test ?_ (valid .half) invalid
    intro s1 s2 h
    have observed := congrArg Regs.FeatureImpl (show s2.regs = userContentOf s1.regs s2.regs from h)
    have same : s2.regs.FeatureImpl = s1.regs.FeatureImpl :=
      observed.trans (by unfold userContentOf; rfl)
    exact featureAt_congr same.symm _
  · exact valid .single
  · exact valid .double

private theorem paired_decodePrefix (see : Int) (sites : List Nat) {p : Prog}
    (paired : PurePublicStatePreserved p) : PurePublicStatePreserved (BtiStep.decodePrefix see sites p) := by
  refine PurePublicStatePreserved.intro ?_
  intro s1 s2 t1 t2 regs rest left right
  let a1 := {s1 with regs := Register.SEE.set see s1.regs}
  let a2 := {s2 with regs := Register.SEE.set see s2.regs}
  have kept : {a1 with regs := a2.regs, mem := a2.mem, events := a2.events} = a2 := by
    cases s1; cases s2; cases rest; rfl
  exact paired_bumps sites paired a1 a2 t1 t2 (userContentRegsEq_SEE_set see regs) kept
    (by simpa only [BtiStep.decodePrefix, Prog.run_setRegs] using left)
    (by simpa only [BtiStep.decodePrefix, Prog.run_setRegs] using right)

theorem fmov_cases_paired :
    ∀ c ∈ EodCases.cases Fmov.body Fmov.form.seeIndex [],
      ∀ (real : Type) [SailReal real] (x : Fmov.Fields),
        PurePublicStatePreserved (c.prog real x) := by
  intro c hc real _ x
  rcases List.mem_cons.mp hc with rfl | hc
  · exact paired_decodePrefix _ [] (fmovBody_paired false x)
  rcases List.mem_cons.mp hc with rfl | hc
  · exact paired_decodePrefix _ [] (fmovBody_paired true x)
  cases hc


open FmovGen in
private def generalMoveValue (k : Kind) (n : BitVec 5) (r : Regs) : BitVec k.fw :=
  Sail.BitVec.castWidth (Sail.BitVec.extractLsb (readI k n r) (k.fw - 1) 0)

open FmovGen in
private def generalMoveFPWrite (k : Kind) (d : BitVec 5) (value : BitVec k.fw) (r : Regs) :
    BitVec (if k = .top then 128 else k.fw) :=
  match k with
  | .single => value
  | .double => value
  | .halfW => value
  | .halfX => value
  | .top => Forms.VectorArithmetic.Parts.write true ⟨d.toNat, d.isLt⟩ value r

open FmovGen in
private theorem generalMoveFPWrite_eq (k : Kind) (d : BitVec 5) (value : BitVec k.fw) :
    writeF k d value = SimdReg.writeV ⟨d.toNat, d.isLt⟩ (generalMoveFPWrite k d value) := by
  cases k <;> rfl

open FmovGen in
private def generalMove (k : Kind) (itoF : Bool) (d n : BitVec 5) : Prog :=
  if itoF then
    SimdReg.writeV ⟨d.toNat, d.isLt⟩ (fun r => generalMoveFPWrite k d (generalMoveValue k n r) r)
  else GprResult.prog [] d (fun r => Sail.BitVec.zeroExtend (readF k n r) 64)

open FmovGen in
private theorem generalMove_run (k : Kind) (itoF : Bool) (d n : BitVec 5) (s : State) :
    (movBody k itoF d n).run s = (generalMove k itoF d n).run s := by
  cases itoF
  · simp only [movBody, generalMove, Bool.false_eq_true, ↓reduceIte, Prog.run_peek]
    rfl
  · simp only [movBody, generalMove, ↓reduceIte, Prog.run_peek]
    change (writeF k d (generalMoveValue k n s.regs)).run s = _
    rw [generalMoveFPWrite_eq]
    exact writeV_run_read ⟨d.toNat, d.isLt⟩ (generalMoveValue k n) (generalMoveFPWrite k d) s

private def discardMerging (p : Prog) : Prog :=
  testRegs streaming (askFullA64 fun _ => p) p

private theorem discardMerging_run (p : Prog) (fpcr : BitVec 64) (s : State) :
    (askMerging (fun _ => fpcr) fun _ => p).run s = (discardMerging p).run s := by
  rw [askMerging_run]
  cases h : streaming s.regs <;>
    simp only [mergePlan, discardMerging, h, SimdAccess.testRegs, Prog.run_test,
      askFullA64_run, Bool.false_eq_true, ↓reduceIte]
  all_goals rfl

private theorem discardMerging_public {p : Prog} (h : PublicControlProg p) :
    PublicControlProg (discardMerging p) :=
  testAccess_public (by simd_reads fun _ a => a) (askFullA64_public (fun _ => h)) h

private theorem discardMerging_paired {p : Prog} (control : PublicControlProg p)
    (paired : PurePublicStatePreserved p) : PurePublicStatePreserved (discardMerging p) := by
  let Preserves (q : Prog) := PublicControlProg q → PurePublicStatePreserved q
  have closed : SimdControlFacts.ControlClosed Preserves := {
    test := fun hyes hno h => paired_test h.1 (hyes h.2.1) (hno h.2.2)
    bump := fun tail h => paired_bump (tail h) }
  have h := discardMerging_public control
  exact paired_test h.1 (SimdControlFacts.askFullA64 closed (fun _ _ => paired) h.2.1) paired

open FmovGen in
private theorem generalMove_public (k : Kind) (itoF : Bool) (d n : BitVec 5) :
    PublicControlProg (generalMove k itoF d n) := by
  unfold generalMove
  cases itoF
  · exact gprResult_prog_publicControlProg _ _ _
  · exact writeVector_public ⟨d.toNat, d.isLt⟩
      (fun r => generalMoveFPWrite k d (generalMoveValue k n r) r)

open FmovGen in
private theorem generalMove_paired (k : Kind) (itoF : Bool) (d n : BitVec 5) :
    PurePublicStatePreserved (generalMove k itoF d n) := by
  unfold generalMove
  cases itoF
  · exact PurePublicStatePreserved.intro fun s1 s2 t1 t2 =>
      prog_pure_publicStatePreserved (GprResult.prog [] d _) [] (.setRegs .done) rfl
        (gprResult_prog_publicControlProg _ _ _) s1 s2 t1 t2
        (ProgSafeOn.of_safe (.setRegs .done)) (ProgSafeOn.of_safe (.setRegs .done))
  · exact writeVector_paired ⟨d.toNat, d.isLt⟩
      (fun r => generalMoveFPWrite k d (generalMoveValue k n r) r)

open FmovGen in
private theorem fmovGenProgram_paired (k : Kind) (itoF : Bool) (d n : BitVec 5) :
    PurePublicStatePreserved (program k itoF d n) := by
  let tail := BtiStep.bumps [4196, 4197] (generalMove k itoF d n)
  have exactRun (s : State) : (program k itoF d n).run s = (checkFpen (discardMerging tail)).run s := by
    unfold program
    apply checkFpen_run_congr
    intro t
    rw [Prog.run_peek, discardMerging_run]
    simp only [discardMerging, SimdAccess.testRegs, Prog.run_test, askFullA64_run, tail,
      BtiStep.run_bumps, generalMove_run]
  have publicTail : PublicControlProg tail :=
    bumps_publicControlProg _ _ (generalMove_public k itoF d n)
  have pairedTail : PurePublicStatePreserved tail := paired_bumps _ (generalMove_paired k itoF d n)
  have paired := paired_fpCheck (discardMerging_public publicTail) (discardMerging_paired publicTail pairedTail)
  refine PurePublicStatePreserved.intro ?_
  intro s1 s2 t1 t2 regs rest left right
  rw [exactRun] at left right
  exact paired s1 s2 t1 t2 regs rest left right

open FmovGen in
private theorem fmovGenTail_paired (bti : Bool) (x : Fields) :
    PurePublicStatePreserved (tail bti x) := by
  have accept (k : Kind) : PurePublicStatePreserved (valid bti k x) :=
    paired_eod bti (fmovGenProgram_paired k _ _ _)
  have reject : PurePublicStatePreserved (invalid bti) := paired_eod bti (paired_raise _)
  unfold tail
  repeat' split
  all_goals first
  | exact accept _
  | exact reject
  | exact paired_test (fun _ _ h => featureAt_congr
      (agree_features (accessRegs_agree h) (by decide)) .FEAT_FP16) (accept _) reject

private theorem fmovGenBody_paired (real : Type) [SailReal real] (bti : Bool) (x : FmovGen.Fields) :
    PurePublicStatePreserved (FmovGen.body real bti x) := by
  classical
  by_cases lawful : SailReal.Laws real
  · letI := lawful
    rw [FmovGen.body, Case.ofLawful_prog]
    exact paired_bumps _ (fmovGenTail_paired bti x)
  · simpa only [FmovGen.body, Case.ofLawful, dite_eq_right lawful] using
      (PurePublicStatePreserved.intro fun s1 s2 t1 t2 =>
        prog_pure_publicStatePreserved .done [] .done rfl PublicControlProg.done s1 s2 t1 t2
          (ProgSafeOn.of_safe .done) (ProgSafeOn.of_safe .done))

theorem fmovGen_cases_paired :
    ∀ c ∈ Sign.RealEndOfDecode.cases FmovGen.body FmovGen.form.seeIndex,
      ∀ (real : Type) [SailReal real] (x : FmovGen.Fields),
        PurePublicStatePreserved (c.prog real x) := by
  intro c hc real _ x
  rcases List.mem_cons.mp hc with rfl | hc
  · exact paired_decodePrefix _ [] (fmovGenBody_paired real false x)
  rcases List.mem_cons.mp hc with rfl | hc
  · exact paired_decodePrefix _ [] (fmovGenBody_paired real true x)
  cases hc

end IsaWitness.Std.Leak
end
