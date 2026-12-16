/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.UserEndFrame
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleEpilogue
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

/-!
# `ModelIface.Step.TwoRun.CycleEnd`: the cycle end `userEnd` in closed form (D1678, C6 2a.4)

`userEnd` is `SPEPostExecution` (the identity with no SPE sample in flight), `userEndCore`
(`endCoreFn`: `InGuardedPage := false`, `PSTATE.BTYPE := BTypeNext` unless ERET, `BTypeNext := 0`,
`_PC` advanced unless a branch was taken, the AArch32 IT advance if `ShouldAdvanceIT`;
`userEndCore_run'`), then `SSAdvance` when `ShouldAdvanceSS`: with software step disabled
(`CycleEndRouting`) it keeps the registers, and on every path it keeps memory, tags, events and
`choiceState` (`ss_nonOcc`); it may draw (`choiceOcc`). `endCore_frames` / `endCore_agree`: the
footprint `endFp`, and equal writes from agreement on `endReads`. `userEnd_run` assembles them.
-/

public section
namespace IsaWitness.ModelIface.Step.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- `AArch32_ITAdvance` as a register function. -/
@[expose] noncomputable def itAdv (r : Regs) : Regs :=
  if Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb r.PSTATE.IT 2 0) == 0b000#3 then
    { r with PSTATE := { r.PSTATE with IT := 0b00000000#8 } }
  else
    let it := Sail.BitVec.updateSubrange r.PSTATE.IT 4 0
      ((Sail.BitVec.extractLsb r.PSTATE.IT 4 0) <<< 1)
    { r with PSTATE := { r.PSTATE with IT := it } }

/-- Step 1 of `endCoreFn`: clear `InGuardedPage`. -/
@[expose] noncomputable def endIGPf (r : Regs) : Regs := Register.InGuardedPage.set false r

/-- Step 2 of `endCoreFn`: `PSTATE.BTYPE := BTypeNext` unless ERET, then `BTypeNext := 0`. -/
@[expose] noncomputable def endBTf (r : Regs) : Regs :=
  let eret := Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb
    (Register.__ThisInstr.get r) 31 12) == 0b11010110100111110000#20
  let r2 := if !eret then { r with PSTATE := { r.PSTATE with BTYPE := r.BTypeNext } } else r
  { r2 with BTypeNext := 0b00#2 }

/-- Step 3 of `endCoreFn`: advance `_PC` by the instruction length unless a branch was taken. -/
@[expose] noncomputable def endPCf (r : Regs) : Regs :=
  if !(Register.__BranchTaken.get r) then
    let pc := Sail.BitVec.extractLsb (BitVec.addInt r._PC
      (fdiv_int (if Register.__ThisInstrEnc.get r == __InstrEnc.__T16 then 16 else 32) 8)) 63 0
    { r with _PC := pc }
  else r

/-- Step 4 of `endCoreFn`: the IT advance. -/
@[expose] noncomputable def endITf (r : Regs) : Regs :=
  if Register.ShouldAdvanceIT.get r then itAdv r else r

/-- `userEndCore` as a register function (`userEndCore_run'`). -/
@[expose] noncomputable def endCoreFn (r : Regs) : Regs :=
  let r1 := Register.InGuardedPage.set false r
  let eret := Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb
    (Register.__ThisInstr.get r1) 31 12) == 0b11010110100111110000#20
  let r2 := if !eret then { r1 with PSTATE := { r1.PSTATE with BTYPE := r1.BTypeNext } } else r1
  let r3 := { r2 with BTypeNext := 0b00#2 }
  let r4 := if !(Register.__BranchTaken.get r3) then
      let pc := Sail.BitVec.extractLsb (BitVec.addInt r3._PC
        (fdiv_int (if Register.__ThisInstrEnc.get r3 == __InstrEnc.__T16 then 16 else 32) 8)) 63 0
      { r3 with _PC := pc }
    else r3
  if Register.ShouldAdvanceIT.get r4 then itAdv r4 else r4

/-- `endCoreFn` is the four steps in order. -/
theorem endCoreFn_steps (r : Regs) : endCoreFn r = endITf (endPCf (endBTf (endIGPf r))) := rfl

private theorem eret_run (u : State) : (AArch64_ExecutingERETInstr () : SailM Bool) u =
    .ok (Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb
      (Register.__ThisInstr.get u.regs) 31 12) == 0b11010110100111110000#20) u := by
  unfold ArmFull.Functions.AArch64_ExecutingERETInstr ArmFull.Functions.ThisInstr
  simp only [bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply, PreSail.writeReg_apply]

private theorem len_run (u : State) : (ThisInstrLength () : SailM Int) u =
    .ok (if Register.__ThisInstrEnc.get u.regs == __InstrEnc.__T16 then 16 else 32) u := by
  unfold ArmFull.Functions.ThisInstrLength
  simp only [bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply, PreSail.writeReg_apply]

private theorem it_run (u : State) : (AArch32_ITAdvance () : SailM Unit) u =
    .ok () { u with regs := itAdv u.regs } := by
  unfold ArmFull.Functions.AArch32_ITAdvance itAdv
  simp only [bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply, PreSail.writeReg_apply]
  repeat' split
  all_goals first | rfl | simp_all

/-- `endCoreFn` in the get/set shape the source normalises to (definitionally equal). -/
private noncomputable def endCoreGS (r : Regs) : Regs :=
  let r1 := Register.InGuardedPage.set false r
  let eret := Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb
    (Register.__ThisInstr.get r1) 31 12) == 0b11010110100111110000#20
  let r2 := if !eret then
      Register.PSTATE.set { Register.PSTATE.get r1 with BTYPE := Register.BTypeNext.get r1 } r1
    else r1
  let r3 := Register.BTypeNext.set 0b00#2 r2
  let r4 := if !(Register.__BranchTaken.get r3) then
      Register._PC.set (Sail.BitVec.extractLsb (BitVec.addInt (Register._PC.get r3)
        (fdiv_int (if Register.__ThisInstrEnc.get r3 == __InstrEnc.__T16 then 16 else 32) 8))
        63 0) r3
    else r3
  if Register.ShouldAdvanceIT.get r4 then itAdv r4 else r4

private theorem userEndCore_runGS (s : State) :
    userEndCore s = .ok () { s with regs := endCoreGS s.regs } := by
  unfold IsaWitness.Std.UserView.userEndCore endCoreGS
  simp only [bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply, PreSail.writeReg_apply,
    eret_run, len_run, it_run]
  repeat' (split <;> (rename_i h; try simp only [h, ↓reduceIte, bind, EStateM.bind, pure,
    EStateM.pure, PreSail.readReg_apply, PreSail.writeReg_apply, eret_run, len_run, it_run]))
  all_goals rfl

/-- `userEndCore` runs as the register function `endCoreFn`. -/
theorem userEndCore_run' (s : State) :
    userEndCore s = .ok () { s with regs := endCoreFn s.regs } :=
  userEndCore_runGS s

/-- What `userEndCore` writes. -/
@[expose] def endFp : Footprint :=
  [.bBool .InGuardedPage, .pstate .BTYPE, .pstate .IT, .field .BTypeNext, .field ._PC]

/-- `endFp` is l6-prove's single-run `UserEndFrame.userEndFp`. -/
theorem endFp_eq : endFp = IsaWitness.ModelIface.Step.UserEndFrame.userEndFp := rfl

theorem endCore_frames : endFp.Frames endCoreFn := by
  intro r
  simp only [endCoreFn, itAdv]
  repeat' split
  all_goals (simp only [endFp, Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy,
    PField.set, PField.get, Register.InGuardedPage, Regs.ref_Bool, LocAlg.regmap_set_set,
    LocAlg.regmap_set_self] <;> try rfl)

private theorem rt_igp [IsaWitness.ModelIface.Step.StepFacts] (s : State) :
    StepInt.CycleEndRouting { s with regs := endIGPf s.regs } ↔ StepInt.CycleEndRouting s := by
  rw [cycleEndRouting_iff, cycleEndRouting_iff]
  exact Iff.rfl

private theorem rt_bt [IsaWitness.ModelIface.Step.StepFacts] (s : State) :
    StepInt.CycleEndRouting { s with regs := endBTf s.regs } ↔ StepInt.CycleEndRouting s := by
  rw [cycleEndRouting_iff, cycleEndRouting_iff]
  simp only [endBTf]
  split <;> exact Iff.rfl

private theorem rt_pc [IsaWitness.ModelIface.Step.StepFacts] (s : State) :
    StepInt.CycleEndRouting { s with regs := endPCf s.regs } ↔ StepInt.CycleEndRouting s := by
  rw [cycleEndRouting_iff, cycleEndRouting_iff]
  simp only [endPCf]
  split <;> exact Iff.rfl

private theorem rt_it [IsaWitness.ModelIface.Step.StepFacts] (s : State) :
    StepInt.CycleEndRouting { s with regs := endITf s.regs } ↔ StepInt.CycleEndRouting s := by
  rw [cycleEndRouting_iff, cycleEndRouting_iff]
  simp only [endITf, itAdv]
  repeat' split
  all_goals exact Iff.rfl

theorem endRouting [IsaWitness.ModelIface.Step.StepFacts] (s : State) :
    StepInt.CycleEndRouting { s with regs := endCoreFn s.regs } ↔ StepInt.CycleEndRouting s := by
  rw [endCoreFn_steps]
  exact (rt_it { s with regs := endPCf (endBTf (endIGPf s.regs)) }).trans
    ((rt_pc { s with regs := endBTf (endIGPf s.regs) }).trans
      ((rt_bt { s with regs := endIGPf s.regs }).trans (rt_igp s)))

theorem endSS (r : Regs) : (endCoreFn r).ShouldAdvanceSS = r.ShouldAdvanceSS := by
  simp only [endCoreFn, itAdv]
  repeat' split
  all_goals rfl

/-- Every state component but the registers and `choiceOcc`. -/
@[expose] noncomputable def nonOcc (s : State) := (s.mem, s.tags, s.events, s.choiceState)
set_option maxRecDepth 100000 in
open IsaWitness.Std.Kit.Core.ObservationFrame in
source_projection_frame ss_nonOcc : SSAdvance () using nonOcc

theorem endPC (r : Regs) : (endCoreFn r)._PC = (if !(Register.__BranchTaken.get r) then
    Sail.BitVec.extractLsb (BitVec.addInt r._PC
      (fdiv_int (if Register.__ThisInstrEnc.get r == __InstrEnc.__T16 then 16 else 32) 8)) 63 0
    else r._PC) := by
  simp only [endCoreFn, itAdv]
  repeat' split
  all_goals first | rfl | simp_all

theorem endBTYPE (r : Regs) : (endCoreFn r).PSTATE.BTYPE = (if !(Sail.BitVec.castWidth (m := 20)
    (Sail.BitVec.extractLsb (Register.__ThisInstr.get r) 31 12) == 0b11010110100111110000#20)
    then r.BTypeNext else r.PSTATE.BTYPE) := by
  simp only [endCoreFn, itAdv]
  repeat' split
  all_goals first | rfl | simp_all

theorem endIT (r : Regs) : (endCoreFn r).PSTATE.IT = (if Register.ShouldAdvanceIT.get r then
    (if Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb r.PSTATE.IT 2 0) == 0b000#3 then
      0b00000000#8 else
      Sail.BitVec.updateSubrange r.PSTATE.IT 4 0 ((Sail.BitVec.extractLsb r.PSTATE.IT 4 0) <<< 1))
    else r.PSTATE.IT) := by
  simp only [endCoreFn, itAdv]
  repeat' split
  all_goals first | rfl | simp_all

theorem endIGP (r : Regs) : (endCoreFn r).bank_Bool .InGuardedPage = false := by
  simp only [endCoreFn, itAdv]
  repeat' split
  all_goals first | rfl | simp_all

theorem endBTN (r : Regs) : (endCoreFn r).BTypeNext = 0#2 := by
  simp only [endCoreFn, itAdv]
  repeat' split
  all_goals first | rfl | simp_all

/-- What `userEndCore` reads. -/
@[expose] def endReads : List Loc :=
  [.bBitVec_32 .__ThisInstr, .field .BTypeNext, .pstate .BTYPE, .pstate .IT, .field .__BranchTaken,
    .field ._PC, .field .__ThisInstrEnc, .field .ShouldAdvanceIT]

theorem endCore_agree {r r' : Regs} (h : Agree endReads r r') :
    Agree endFp (endCoreFn r) (endCoreFn r') := by
  have hTI : Register.__ThisInstr.get r = Register.__ThisInstr.get r' := by
    have := congrArg (fun q : Regs => q.bank_BitVec_32 .__ThisInstr)
      (h _ (by decide : Loc.bBitVec_32 .__ThisInstr ∈ endReads))
    simpa [Loc.copy] using this
  have hBTN : r.BTypeNext = r'.BTypeNext := by
    have := congrArg (fun q : Regs => q.BTypeNext)
      (h _ (by decide : Loc.field .BTypeNext ∈ endReads))
    simpa [Loc.copy] using this
  have hBT : r.PSTATE.BTYPE = r'.PSTATE.BTYPE := by
    have := congrArg (fun q : Regs => q.PSTATE.BTYPE)
      (h _ (by decide : Loc.pstate .BTYPE ∈ endReads))
    simpa [Loc.copy, PField.set, PField.get] using this
  have hIT : r.PSTATE.IT = r'.PSTATE.IT := by
    have := congrArg (fun q : Regs => q.PSTATE.IT) (h _ (by decide : Loc.pstate .IT ∈ endReads))
    simpa [Loc.copy, PField.set, PField.get] using this
  have hBr : Register.__BranchTaken.get r = Register.__BranchTaken.get r' := by
    have := congrArg (fun q : Regs => q.__BranchTaken)
      (h _ (by decide : Loc.field .__BranchTaken ∈ endReads))
    simpa [Loc.copy] using this
  have hPC : r._PC = r'._PC := by
    have := congrArg (fun q : Regs => q._PC) (h _ (by decide : Loc.field ._PC ∈ endReads))
    simpa [Loc.copy] using this
  have hEnc : Register.__ThisInstrEnc.get r = Register.__ThisInstrEnc.get r' := by
    have := congrArg (fun q : Regs => q.__ThisInstrEnc)
      (h _ (by decide : Loc.field .__ThisInstrEnc ∈ endReads))
    simpa [Loc.copy] using this
  have hSA : Register.ShouldAdvanceIT.get r = Register.ShouldAdvanceIT.get r' := by
    have := congrArg (fun q : Regs => q.ShouldAdvanceIT)
      (h _ (by decide : Loc.field .ShouldAdvanceIT ∈ endReads))
    simpa [Loc.copy] using this
  intro l hl
  simp only [endFp, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl
  · have e : (endCoreFn r).bank_Bool .InGuardedPage =
        (endCoreFn r').bank_Bool .InGuardedPage := by
      rw [endIGP, endIGP]
    simp only [Loc.copy, Register.InGuardedPage, Regs.ref_Bool, e, LocAlg.regmap_set_self]
  · have e : (endCoreFn r).PSTATE.BTYPE = (endCoreFn r').PSTATE.BTYPE := by
      rw [endBTYPE, endBTYPE, hTI, hBTN, hBT]
    simp only [Loc.copy, PField.set, PField.get, e]
  · have e : (endCoreFn r).PSTATE.IT = (endCoreFn r').PSTATE.IT := by
      rw [endIT, endIT, hSA, hIT]
    simp only [Loc.copy, PField.set, PField.get, e]
  · have e : (endCoreFn r).BTypeNext = (endCoreFn r').BTypeNext := by rw [endBTN, endBTN]
    simp only [Loc.copy, e]
  · have e : (endCoreFn r)._PC = (endCoreFn r')._PC := by rw [endPC, endPC, hBr, hPC, hEnc]
    simp only [Loc.copy, e]

/-- Single run: from a state ready for the epilogue, `userEnd` writes `endCoreFn` (the
software-step bookkeeping leaves the registers alone) and changes nothing else but `choiceOcc`. -/
theorem userEnd_run [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts]
    (s : State) (hready : StepInt.CycleEpilogueReady s) :
    ∃ u, StepInt.userEnd s = .ok () u ∧ u.regs = endCoreFn s.regs ∧ nonOcc u = nonOcc s := by
  obtain ⟨idle, step⟩ := (cycleEpilogueReady_iff s).1 hready
  rw [userEnd_eq_core]
  simp only [Bind.bind, EStateM.bind, Debug.Off.spePost_idle_run s idle, userEndCore_run' s]
  have read : (readReg Register.ShouldAdvanceSS : SailM Bool)
      { s with regs := endCoreFn s.regs } =
      .ok (endCoreFn s.regs).ShouldAdvanceSS { s with regs := endCoreFn s.regs } := rfl
  simp only [read]
  split
  · rename_i hss
    have rt := (endRouting s).2 (step ((endSS s.regs).symm.trans hss))
    obtain ⟨noRme, has3, ns, h32, h64, el2, off⟩ := (cycleEndRouting_iff _).1 rt
    obtain ⟨v, u, adv, hregs⟩ := CycleEndRoute.ssAdvance_off_at _ noRme has3 ns h32 h64 el2 off
    cases v
    refine ⟨u, adv, hregs, ?_⟩
    have := ss_nonOcc { s with regs := endCoreFn s.regs }
    rw [adv] at this
    exact this
  · exact ⟨_, rfl, rfl, rfl⟩

end IsaWitness.ModelIface.Step.TwoRun
