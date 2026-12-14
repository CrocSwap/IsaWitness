/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.FpException

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode.FormsStep.FpKit
namespace IsaWitness.ModelIface.Decode.CoreFpSupport
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

/-- A concrete trap-enable setting survives the model's FPCR read mask. -/
theorem readEnabled (s : State) :
    FPCR_read () {s with regs := {s.regs with FPCR := 256#64}} =
      .ok 256#64 {s with regs := {s.regs with FPCR := 256#64}} := by
  rw [fpcr_read_run]
  have mask : fpcrAt {s.regs with FPCR := 256#64} = 256#64 := by
    change 256#64 &&& ~~~0xFFFFFFFFF80040F8#64 = 256#64
    decide
  exact congrArg (fun v => EStateM.Result.ok v {s with regs := {s.regs with FPCR := 256#64}}) mask

open IsaWitness.ModelIface.Decode.FormsStep.FpException
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit

theorem enabled
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [draw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
    [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (noSME : featureAt s.regs .FEAT_SME = false)
    (except : FPExc) (fpcr : BitVec 64)
    (bit : fpcr.getLsbD (cumulativeBit except + 8) = true) :
    let t := bumpState 890 s
    let u := bumpState 6 t
    let v := bumpState 8 u
    ∃ bits : BitVec 8, (Undef.bits 8).run (nextLabel 6 t) u = .ok bits u ∧
      ∀ ase, FPProcessException except fpcr s =
        AArch64_FPTrappedException ase (BitVec.update bits (cumulativeBit except) (Bit 1#1)) v := by
  intro t u v
  obtain ⟨bits, read⟩ := draw.undef_pure (.bits 8) (by trivial) (nextLabel 6 t) u
  refine ⟨bits, read, fun ase => ?_⟩
  have start : FPProcessException except fpcr s =
      (processException except fpcr .done).run s := by
    rw [← processException_run except fpcr s cfg]
    unfold EStateM.bind
    cases FPProcessException except fpcr s <;> rfl
  have gate : trapEnabled except fpcr = true := (trapEnabled_bit fpcr except).trans bit
  have off : streaming t.regs = false := by
    change streaming s.regs = false
    simp only [streaming, noSME, Bool.false_and]
  rw [start, trapProgram_run ase _ v cfg]
  simp only [processException, Prog.run, exceptionGate, gate, ↓reduceIte, bind, EStateM.bind,
    occLabel_run,
    show bumpState 890 s = t from rfl, testRegs_run, off, Bool.false_eq_true,
    takeFP, show bumpState 6 t = u from rfl, read, show bumpState 8 u = v from rfl]

theorem trapResult
    [sa : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [ae : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [draw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    (s : State) (bits : BitVec 8) :
    ∃ (el : BitVec 2) (recd : ExceptionRecord) (u : State), ∃ e t,
      (el = EL1 ∨ el = EL2) ∧
      recd.exceptype = Exception.Exception_FPTrappedException ∧
      (trapProgram bits).run s = AArch64_TakeException el recd u.regs._PC 0 u ∧
      AArch64_TakeException el recd u.regs._PC 0 u = .error e t := by
  let a := bumpState 721 s
  let b := bumpState 137 a
  let c := bumpState 6 b
  let d := bumpState 6 c
  obtain ⟨seed, first⟩ := draw.undef_pure (.model .«ExceptionRecord»)
    (by intro l state; exact ⟨_, rfl⟩) (nextLabel 721 s) a
  obtain ⟨space, second⟩ := draw.undef_pure (.model .«PASpace»)
    (by intro l state; exact ⟨_, rfl⟩) (nextLabel 137 a) b
  obtain ⟨addr, third⟩ := draw.undef_pure (.bits 56) (by trivial) (nextLabel 6 b) c
  obtain ⟨unknown, fourth⟩ := draw.undef_pure (.bits 3) (by trivial) (nextLabel 6 c) d
  let recd := trapSyndrome (fpRecord seed space addr) unknown bits
  have route : (trapProgram bits).run s = (enter recd).run d := by
    simp only [trapProgram, Prog.run, bind, EStateM.bind, occLabel_run,
      show bumpState 721 s = a from rfl, first, show bumpState 137 a = b from rfl, second,
      show bumpState 6 b = c from rfl, third, show bumpState 6 c = d from rfl, fourth, recd]
  let u := BtiStep.bumpsState (el2Sites d.regs) d
  have dest : ∃ el, (el = EL1 ∨ el = EL2) ∧ (enter recd).run d = (take el recd).run u := by
    rw [enter, sa.askEL2_run]
    cases el2At d.regs
    · exact ⟨EL1, .inl rfl, rfl⟩
    change ∃ el, _ ∧ (testRegs hcrTge (take EL2 recd) (take EL1 recd)).run u = _
    rw [testRegs_run]
    split
    · exact ⟨EL2, .inr rfl, rfl⟩
    · exact ⟨EL1, .inl rfl, rfl⟩
  obtain ⟨el, levels, selected⟩ := dest
  obtain ⟨e, t, err⟩ := (ae.ae_take el recd u.regs._PC 0).err u
  refine ⟨el, recd, u, e, t, levels, rfl, (route.trans selected).trans ?_, err⟩
  simp [take, Prog.run, Call.run, Exc.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
    EStateM.get, err]

end IsaWitness.ModelIface.Decode.CoreFpSupport
