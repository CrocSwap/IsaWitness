/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseDecodeReceipts
public import IsaWitness.Chip.GB10.ReleaseDecodeOutcome
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
public import IsaWitness.Std.UserView.Decode.Forms.Internal.BtiNoSError
public import IsaWitness.Std.Kit.GprResult

import all IsaWitness.Chip.GB10.ReleaseDecodeReceipts
import all IsaWitness.Std.Forms.Reversal.ByteCore
import all IsaWitness.Std.Forms.Extract.Core
import all IsaWitness.Std.Forms.Conditional.Core
import all IsaWitness.Std.Forms.Conditional.Common

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.AddSubShift (writeX64)
open IsaWitness.Chip

namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1250000

private def GprProgram (p : Prog) : Prop :=
  ∀ s, CycleExecReady s →
    (∃ t dst value, p.run s = .ok () t ∧ t.regs = writeX64 dst value s.regs) ∨
    p.run s = .error (.User (.Error_Undefined ())) s

private theorem gprProgram_of_shape {p : Prog}
    (shape : (∃ draws dst value, p = GprResult.prog draws dst value) ∨
      p = .raise (fun _ => .Error_Undefined ())) : GprProgram p := by
  intro s _
  rcases shape with ⟨draws, dst, value, rfl⟩ | rfl
  · exact Or.inl ⟨_, dst, value s.regs, GprResult.run draws dst value s, rfl⟩
  · exact Or.inr rfl

open Forms.Conditional in
private theorem selectGprProgram (inc invert : Bool) (x : Operands) :
    GprProgram (execProg (.select inc invert) x) := by
  intro s phase
  let sampled := BtiStep.bumpsState (drawSites (.select inc invert)) s
  have regs : sampled.regs = s.regs := BtiStep.bumpsState_regs _ _
  have idle := ((cycleExecReady_iff s).1 phase).1.off.speIdle
  have remains (taken : Bool) :
      Register.SPESampleInFlight.get (update (.select inc invert) taken x sampled.regs) = false := by
    rw [regs]
    simp only [update]
    unfold writeX64
    split <;> exact idle
  simp only [execProg, BtiStep.run_bumps]
  change (∃ t dst value,
      (Prog.test (fun s => holds x.condition s.regs.PSTATE)
          (branchProg (.select inc invert) true x) (branchProg (.select inc invert) false x)).run sampled =
        .ok () t ∧ t.regs = writeX64 dst value s.regs) ∨ _
  simp only [Prog.run_test, branchProg, Prog.run_setRegs, sampleProg, Prog.run_test, remains,
    Bool.false_eq_true, ↓reduceIte, Prog.run_done]
  split
  · exact Or.inl ⟨_, x.Rd, selectValue inc invert true x sampled.regs, rfl,
      by rw [← regs]; rfl⟩
  · exact Or.inl ⟨_, x.Rd, selectValue inc invert false x sampled.regs, rfl,
      by rw [← regs]; rfl⟩

private structure GprDecodeForm where
  form : Form
  fields : Type
  encode : fields → BitVec 32
  body : fields → SailM Unit
  sites : List Nat
  dispatch : BtiStep.DecodeEq encode body form.seeIndex sites
  exec : BtiStep.ExecSpec fields
  runs : BtiStep.ExecEq body exec
  shape : ∀ x, GprProgram (exec.prog x)

private def gprForm {F : Type} (form : Form) (encode : F → BitVec 32)
    {body : F → SailM Unit} {sites : List Nat} {spec : BtiStep.ExecSpec F}
    (dispatch : BtiStep.DecodeEq encode body form.seeIndex sites)
    (runs : BtiStep.ExecEq body spec)
    (shape : ∀ x, GprProgram (spec.prog x)) : GprDecodeForm :=
  ⟨form, F, encode, body, sites, dispatch, spec, runs, shape⟩

macro "gpr_shape" : tactic => `(tactic|
  (apply gprProgram_of_shape
   first
   | exact Or.inl ⟨_, _, _, rfl⟩
   | (split <;> first | exact Or.inl ⟨_, _, _, rfl⟩ | exact Or.inr rfl)))

private noncomputable def gprForms : List GprDecodeForm := [
  gprForm Forms.AddressRelative.Adr.form Forms.AddressRelative.Adr.encode Forms.AddressRelative.Adr.decode_eq
    (Forms.AddressRelative.exec_eq false Forms.AddressRelative.Adr.operands) (by
      intro x
      simp only [Forms.AddressRelative.execSpec]
      gpr_shape),
  gprForm Forms.AddressRelative.Adrp.form Forms.AddressRelative.Adrp.encode Forms.AddressRelative.Adrp.decode_eq
    (Forms.AddressRelative.exec_eq true Forms.AddressRelative.Adrp.operands) (by
      intro x
      simp only [Forms.AddressRelative.execSpec]
      gpr_shape),
  gprForm Forms.LeadingCount.Clz.form Forms.LeadingCount.Clz.encode Forms.LeadingCount.Clz.decode_eq
    (Forms.LeadingCount.exec_eq false Forms.LeadingCount.Clz.operands) (by
      intro x
      simp only [Forms.LeadingCount.execSpec]
      gpr_shape),
  gprForm Forms.VariableShift.Lslv.form Forms.VariableShift.Lslv.encode Forms.VariableShift.Lslv.decode_eq
    (Forms.VariableShift.exec_eq .ShiftType_LSL Forms.VariableShift.Lslv.operands) (by
      intro x
      simp only [Forms.VariableShift.execSpec]
      gpr_shape),
  gprForm Forms.VariableShift.Lsrv.form Forms.VariableShift.Lsrv.encode Forms.VariableShift.Lsrv.decode_eq
    (Forms.VariableShift.exec_eq .ShiftType_LSR Forms.VariableShift.Lsrv.operands) (by
      intro x
      simp only [Forms.VariableShift.execSpec]
      gpr_shape),
  gprForm Forms.VariableShift.Asrv.form Forms.VariableShift.Asrv.encode Forms.VariableShift.Asrv.decode_eq
    (Forms.VariableShift.exec_eq .ShiftType_ASR Forms.VariableShift.Asrv.operands) (by
      intro x
      simp only [Forms.VariableShift.execSpec]
      gpr_shape),
  gprForm Forms.VariableShift.Rorv.form Forms.VariableShift.Rorv.encode Forms.VariableShift.Rorv.decode_eq
    (Forms.VariableShift.exec_eq .ShiftType_ROR Forms.VariableShift.Rorv.operands) (by
      intro x
      simp only [Forms.VariableShift.execSpec]
      gpr_shape),
  gprForm Forms.MultiplySubLong.Umsubl.form Forms.MultiplySubLong.Umsubl.encode Forms.MultiplySubLong.Umsubl.decode_eq
    (Forms.MultiplySubLong.exec_eq true Forms.MultiplySubLong.Umsubl.operands) (by
      intro x
      simp only [Forms.MultiplySubLong.execSpec]
      gpr_shape),
  gprForm Forms.Reversal.Rbit.form Forms.Reversal.Rbit.encode Forms.Reversal.Rbit.decode_eq
    (Forms.Reversal.Bit.exec_eq Forms.Reversal.Rbit.operands) (by
      intro x
      simp only [Forms.Reversal.Bit.execSpec]
      gpr_shape),
  gprForm Forms.Reversal.Rev.form Forms.Reversal.Rev.encode Forms.Reversal.Rev.decode_eq
    (Forms.Reversal.Byte.exec_eq Forms.Reversal.Rev.operands) (by
      intro x
      simp only [Forms.Reversal.Byte.execSpec, Forms.Reversal.Byte.execProg]
      gpr_shape),
  gprForm Forms.Reversal.Rev16.form Forms.Reversal.Rev16.encode Forms.Reversal.Rev16.decode_eq
    (Forms.Reversal.Byte.exec_eq Forms.Reversal.Rev16.operands) (by
      intro x
      simp only [Forms.Reversal.Byte.execSpec, Forms.Reversal.Byte.execProg]
      gpr_shape),
  gprForm Forms.Extract.Extr.form Forms.Extract.Extr.encode Forms.Extract.Extr.decode_eq
    (Forms.Extract.exec_eq Forms.Extract.Extr.operands) (by
      intro x
      simp only [Forms.Extract.execSpec, Forms.Extract.execProg]
      gpr_shape),
  gprForm Forms.Multiply.Madd.form Forms.Multiply.Madd.encode Forms.Multiply.Madd.decode_eq
    (Forms.Multiply.exec_eq Forms.Multiply.Madd.op Forms.Multiply.Madd.operands) (by
      intro x
      simp only [Forms.Multiply.execSpec, Forms.Multiply.execProg]
      gpr_shape),
  gprForm Forms.Multiply.Msub.form Forms.Multiply.Msub.encode Forms.Multiply.Msub.decode_eq
    (Forms.Multiply.exec_eq Forms.Multiply.Msub.op Forms.Multiply.Msub.operands) (by
      intro x
      simp only [Forms.Multiply.execSpec, Forms.Multiply.execProg]
      gpr_shape),
  gprForm Forms.Multiply.Smulh.form Forms.Multiply.Smulh.encode Forms.Multiply.Smulh.decode_eq
    (Forms.Multiply.exec_eq Forms.Multiply.Smulh.op Forms.Multiply.Smulh.operands) (by
      intro x
      simp only [Forms.Multiply.execSpec, Forms.Multiply.execProg]
      gpr_shape),
  gprForm Forms.Multiply.Umulh.form Forms.Multiply.Umulh.encode Forms.Multiply.Umulh.decode_eq
    (Forms.Multiply.exec_eq Forms.Multiply.Umulh.op Forms.Multiply.Umulh.operands) (by
      intro x
      simp only [Forms.Multiply.execSpec, Forms.Multiply.execProg]
      gpr_shape),
  gprForm Forms.Multiply.Smaddl.form Forms.Multiply.Smaddl.encode Forms.Multiply.Smaddl.decode_eq
    (Forms.Multiply.exec_eq Forms.Multiply.Smaddl.op Forms.Multiply.Smaddl.operands) (by
      intro x
      simp only [Forms.Multiply.execSpec, Forms.Multiply.execProg]
      gpr_shape),
  gprForm Forms.Multiply.Umaddl.form Forms.Multiply.Umaddl.encode Forms.Multiply.Umaddl.decode_eq
    (Forms.Multiply.exec_eq Forms.Multiply.Umaddl.op Forms.Multiply.Umaddl.operands) (by
      intro x
      simp only [Forms.Multiply.execSpec, Forms.Multiply.execProg]
      gpr_shape),
  gprForm Forms.AddSubCarry.Adc.form Forms.AddSubCarry.Adc.encode Forms.AddSubCarry.Adc.decode_eq
    (Forms.AddSubCarry.exec_eq false false Forms.AddSubCarry.Adc.operands) (by
      intro x
      simp only [Forms.AddSubCarry.execSpec, Forms.AddSubCarry.execProg]
      gpr_shape),
  gprForm Forms.AddSubCarry.Sbc.form Forms.AddSubCarry.Sbc.encode Forms.AddSubCarry.Sbc.decode_eq
    (Forms.AddSubCarry.exec_eq false true Forms.AddSubCarry.Sbc.operands) (by
      intro x
      simp only [Forms.AddSubCarry.execSpec, Forms.AddSubCarry.execProg]
      gpr_shape),
  gprForm Forms.Conditional.Csel.form Forms.Conditional.Csel.encode Forms.Conditional.Csel.decode_eq
    (Forms.Conditional.exec_eq (.select false false) Forms.Conditional.Csel.operands)
    (fun x => selectGprProgram false false (Forms.Conditional.Csel.operands x)),
  gprForm Forms.Conditional.Csinc.form Forms.Conditional.Csinc.encode Forms.Conditional.Csinc.decode_eq
    (Forms.Conditional.exec_eq (.select true false) Forms.Conditional.Csinc.operands)
    (fun x => selectGprProgram true false (Forms.Conditional.Csinc.operands x)),
  gprForm Forms.Conditional.Csinv.form Forms.Conditional.Csinv.encode Forms.Conditional.Csinv.decode_eq
    (Forms.Conditional.exec_eq (.select false true) Forms.Conditional.Csinv.operands)
    (fun x => selectGprProgram false true (Forms.Conditional.Csinv.operands x)),
  gprForm Forms.Conditional.Csneg.form Forms.Conditional.Csneg.encode Forms.Conditional.Csneg.decode_eq
    (Forms.Conditional.exec_eq (.select true true) Forms.Conditional.Csneg.operands)
    (fun x => selectGprProgram true true (Forms.Conditional.Csneg.operands x))
]

noncomputable def gb10GprDecodeForms : List Form := gprForms.map (·.form)

theorem gb10GprDecodeForms_length : gb10GprDecodeForms.length = 24 := by
  unfold gb10GprDecodeForms gprForms
  rfl

theorem gb10GprDecodeForms_in_release {f : Form} (present : f ∈ gb10GprDecodeForms) :
    f ∈ releaseDecodeReceipts.map Prod.fst := by
  simp only [gb10GprDecodeForms, gprForms, gprForm, List.map_cons, List.map_nil, List.mem_cons,
    List.mem_nil_iff, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply List.mem_iff_getElem.2
  · exact ⟨18, by decide, rfl⟩
  · exact ⟨19, by decide, rfl⟩
  · exact ⟨29, by decide, rfl⟩
  · exact ⟨37, by decide, rfl⟩
  · exact ⟨38, by decide, rfl⟩
  · exact ⟨57, by decide, rfl⟩
  · exact ⟨64, by decide, rfl⟩
  · exact ⟨69, by decide, rfl⟩
  · exact ⟨43, by decide, rfl⟩
  · exact ⟨44, by decide, rfl⟩
  · exact ⟨63, by decide, rfl⟩
  · exact ⟨36, by decide, rfl⟩
  · exact ⟨5, by decide, rfl⟩
  · exact ⟨40, by decide, rfl⟩
  · exact ⟨47, by decide, rfl⟩
  · exact ⟨55, by decide, rfl⟩
  · exact ⟨67, by decide, rfl⟩
  · exact ⟨13, by decide, rfl⟩
  · exact ⟨56, by decide, rfl⟩
  · exact ⟨65, by decide, rfl⟩
  · exact ⟨30, by decide, rfl⟩
  · exact ⟨31, by decide, rfl⟩
  · exact ⟨32, by decide, rfl⟩
  · exact ⟨33, by decide, rfl⟩

/-- The actual selected instruction and its form-specific premises at the latch.
Extra is the program state predicate carried through the actual ordinary result. -/
def gb10GprDecodeSelected (Extra : State → Prop) (s : State) : Prop :=
  ∃ row ∈ gprForms, ∃ x : row.fields,
    row.encode x = Register.«__ThisInstr».get s.regs ∧
    UserReady row.form s ∧ MatchesChipFull gb10 s.regs ∧
    (let after := BtiStep.bumpsState row.sites {s with regs := Register.SEE.set row.form.seeIndex s.regs}
     Extra after ∧ (∀ t, row.body x after = .ok () t → Extra t))

private theorem gprBody_cert {Extra : State → Prop} (row : GprDecodeForm) (x : row.fields)
    (s : State) (phase : CycleExecReady s) (extra : Extra s)
    (extraAfter : ∀ t, row.body x s = .ok () t → Extra t) :
    AvoidsSErrorAt (row.body x) s ∧ NoSee (row.body x s) ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (row.body x s) := by
  have source := row.runs x s ((cycleExecReady_iff s).1 phase).1.user.el0
  rcases row.shape x s phase with ⟨t, dst, value, result, regs⟩ | undefined
  · have actual : row.body x s = .ok () t := source.trans result
    have finish := cycleExecReady_writeX64 s phase dst value
    exact cycleDecodeOutcome_of_ok actual ⟨UserView.cycleExecReady_sameRegs regs finish, extraAfter t actual⟩
  · exact cycleDecodeOutcome_of_undefined (source.trans undefined) ⟨phase, extra⟩

/-- These scalar decoders share the ordinary GPR-write frame and the actual
end-of-decode outcome, with their checked Undefined guards retained. -/
theorem gb10_gprDecode_selected {real : Type} [SailReal real] {Extra : State → Prop} (s : State)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (selected : gb10GprDecodeSelected Extra s) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) := by
  obtain ⟨row, _, x, word, ready, chip, extra⟩ := selected
  dsimp only
  rw [← word]
  have before := ((cycleExecReady_iff s).1 phase).1
  have see := cycleExecReady_see s row.form.seeIndex phase
  have after := UserView.cycleExecReady_sameRegs (BtiStep.bumpsState_regs row.sites _) see
  have ordinary := gprBody_cert row x _ after extra.1 extra.2
  have decoded := row.dispatch real x s.regs._PC.toNat s (BtiStep.ready_see row.form s ready)
  refine ⟨noSError_a64_bti_at (body := row.body) (sites := row.sites) x s ready before.off
    before.btt decoded (fun _ => ⟨ordinary.1, ordinary.2.1⟩), ?_⟩
  exact gb10_cycleOutcome_of_bti row.dispatch x s ready before.off latch chip see ordinary.2

end IsaWitness.Chip.GB10
end
