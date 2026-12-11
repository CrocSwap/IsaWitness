/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubImm.Core
public import IsaWitness.Std.Forms.Branch.B
import all IsaWitness.Std.Forms.Branch.B
public import IsaWitness.Std.Forms.Branch.BL
import all IsaWitness.Std.Forms.Branch.BL
public import IsaWitness.Std.Forms.Branch.BCond
import all IsaWitness.Std.Forms.Branch.BCond
public import IsaWitness.Std.Forms.Branch.CBZ
import all IsaWitness.Std.Forms.Branch.CBZ
public import IsaWitness.Std.Forms.Branch.CBNZ
import all IsaWitness.Std.Forms.Branch.CBNZ
public import IsaWitness.Std.Forms.Branch.TBZ
import all IsaWitness.Std.Forms.Branch.TBZ
public import IsaWitness.Std.Forms.Branch.TBNZ
import all IsaWitness.Std.Forms.Branch.TBNZ
public import IsaWitness.Std.Forms.Branch.BR
import all IsaWitness.Std.Forms.Branch.BR
public import IsaWitness.Std.Forms.Branch.BLR
import all IsaWitness.Std.Forms.Branch.BLR
public import IsaWitness.Std.Kit.ReadyBtiStep
public import IsaWitness.Std.Forms.Branch.RET
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.ReadyBtiStep
import all IsaWitness.Std.Forms.Branch.RET

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.BtiStep IsaWitness.Std.Decode
set_option autoImplicit false

namespace IsaWitness.Std.ReadyBtiStep

variable {F : Type}

private theorem offWithConfig {f : Form} {enc : F → BitVec 32} {body : F → SailM Unit} {E : ExecSpec F} {ks : List Nat}
    (hdec : BtiStep.DecodeEq enc body f.seeIndex ks) (hexec : ExecEq body E) (real : Type) [SailReal real] (x : F) (pc : Int) (s : State)
    (input : ExecutionConfig s.regs) (see : Register.SEE.get s.regs < f.seeIndex) (h : (caseOff E f.seeIndex ks).ctx.Holds s.regs) :
    __DecodeA64 (real := real) pc (enc x) s = ((caseOff E f.seeIndex ks).prog real x).run s := by
  have hbti : featureAt s.regs .FEAT_BTI = false := by
    have := h _ (List.Mem.head _); simpa [Atom.holds] using this
  rw [hdec real x pc s (decide_eq_true see)]
  simp only [caseOff, decodePrefix, Prog.run_setRegs, run_bumps]
  generalize hs2 : bumpsState ks { s with regs := Register.SEE.set f.seeIndex s.regs } = s2
  have cfg : ExecutionConfig s2.regs := by rw [← hs2, bumpsState_regs]; exact ⟨input.el0, input.aarch64, input.aa64el0, input.noAArch32Above, input.implementationParameters⟩
  have hb2 : featureAt s2.regs .FEAT_BTI = false := by rw [← hs2, bumpsState_regs]; exact hbti
  simp only [EStateM.bind, eod_off s2 hb2]
  exact hexec x _ cfg

private theorem onWithConfig {f : Form} {enc : F → BitVec 32} {body : F → SailM Unit} {E : ExecSpec F} {ks : List Nat}
    (hdec : BtiStep.DecodeEq enc body f.seeIndex ks) (hexec : ExecEq body E) (real : Type) [SailReal real] (x : F) (pc : Int) (s : State)
    (input : ExecutionConfig s.regs) (see : Register.SEE.get s.regs < f.seeIndex) (h : (caseOn E f.seeIndex ks).ctx.Holds s.regs) :
    __DecodeA64 (real := real) pc (enc x) s = ((caseOn E f.seeIndex ks).prog real x).run s := by
  have hbti : featureAt s.regs .FEAT_BTI = true := by
    have := h _ (List.Mem.head _); simpa [Atom.holds] using this
  rw [hdec real x pc s (decide_eq_true see)]
  simp only [caseOn, decodePrefix, Prog.run_setRegs, run_bumps, Prog.run_test]
  generalize hs2 : bumpsState ks { s with regs := Register.SEE.set f.seeIndex s.regs } = s2
  have cfg : ExecutionConfig s2.regs := by rw [← hs2, bumpsState_regs]; exact ⟨input.el0, input.aarch64, input.aa64el0, input.noAArch32Above, input.implementationParameters⟩
  have hb2 : featureAt s2.regs .FEAT_BTI = true := by rw [← hs2, bumpsState_regs]; exact hbti
  have nrw : s2.regs.PSTATE.nRW = 0#1 := by rw [← hs2, bumpsState_regs]; exact input.aarch64
  have aa : featureAt s2.regs .FEAT_AA64EL0 = true := by rw [← hs2, bumpsState_regs]; exact input.aa64el0
  simp only [EStateM.bind, eod_on_btc s2 hb2 nrw aa, btc_run s2 hb2 nrw aa]
  cases hb : btiFault s2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hexec x _ cfg
  · simp only [↓reduceIte, Prog.run_call, Call.run, Exc.run, bteAt_run]
    obtain ⟨e, s', he⟩ := (ae_bte (pcBits s2)).err s2
    rw [he]

theorem decodeCaseWithConfig {f : Form} {enc : F → BitVec 32} {body : F → SailM Unit} {E : ExecSpec F} {ks : List Nat}
    (hdec : BtiStep.DecodeEq enc body f.seeIndex ks) (hexec : ExecEq body E) :
    ∀ c ∈ cases E f.seeIndex ks, ∀ (real : Type) [SailReal real] (x : F) (pc : Int) (s : State),
      ExecutionConfig s.regs → Register.SEE.get s.regs < f.seeIndex → c.ctx.Holds s.regs → __DecodeA64 (real := real) pc (enc x) s = (c.prog real x).run s := by
  intro c hc real _ x pc s input see hctx
  rcases List.mem_cons.1 hc with rfl | hc
  · exact offWithConfig hdec hexec real x pc s input see hctx
  rcases List.mem_cons.1 hc with rfl | hc
  · exact onWithConfig hdec hexec real x pc s input see hctx
  cases hc

/-- The architectural BTI bit selects a case on the same input state. -/
private theorem chooseConfiguredCase {f : Form} {enc : F → BitVec 32}
    {body : F → SailM Unit} {E : ExecSpec F} {ks : List Nat}
    (decoded : BtiStep.DecodeEq enc body f.seeIndex ks) (executed : ExecEq body E)
    (real : Type) [SailReal real] (x : F) (pc : Int) (state : State)
    (input : ExecutionConfig state.regs) (see : Register.SEE.get state.regs < f.seeIndex) :
    ∃ case ∈ cases E f.seeIndex ks, case.ctx.Holds state.regs ∧
      __DecodeA64 (real := real) pc (enc x) state = (case.prog real x).run state := by
  have selected : ∃ case ∈ cases E f.seeIndex ks, case.ctx.Holds state.regs := by
    cases enabled : featureAt state.regs .FEAT_BTI
    · refine ⟨caseOff E f.seeIndex ks, by simp [cases], ?_⟩
      intro atom member
      simp only [caseOff, List.mem_singleton] at member
      subst atom
      simp [Atom.holds, enabled]
    · refine ⟨caseOn E f.seeIndex ks, by simp [cases], ?_⟩
      intro atom member
      simp only [caseOn, List.mem_singleton] at member
      subst atom
      simp [Atom.holds, enabled]
  obtain ⟨case, member, accepts⟩ := selected
  exact ⟨case, member, accepts, decodeCaseWithConfig decoded executed case member real x pc state input see accepts⟩

end IsaWitness.Std.ReadyBtiStep

namespace IsaWitness.Std.Forms.Branch.RET

private theorem decodeWithSee : BtiStep.DecodeEq encode body form.seeIndex [4009] := by
  intro real _ x pc s see
  rw [(binding x).dispatch real pc s see]
  simp (config := {decide := true}) only [decode_ret_aarch64_instrs_branch_unconditional_register, body, undefined_BranchType,
    internal_pick_at, PreSail.internal_pick_at, bind, EStateM.bind, occLabel_run,
    get, getThe, MonadStateOf.get, EStateM.get, PreSail.chooseAt, pure, EStateM.pure,
    BitVec.reduceBEq, ↓reduceIte, BtiStep.bumpsState, List.foldl,
    Sail.Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast]
  all_goals rfl

theorem decodeAtConfiguredEl0 (real : Type) [SailReal real] (x : Fields) (pc : Int) (s : State)
    (input : ReadyBtiStep.ExecutionConfig s.regs) (see : Register.SEE.get s.regs < form.seeIndex) :
    ∃ case ∈ spec.cases, case.ctx.Holds s.regs ∧
      __DecodeA64 (real := real) pc (encode x) s = (case.prog real x).run s :=
  ReadyBtiStep.chooseConfiguredCase decodeWithSee exec_eq real x pc s input see

end IsaWitness.Std.Forms.Branch.RET

namespace IsaWitness.Std.Forms.Branch.B

private theorem decodeWithSee : BtiStep.DecodeEq encode body form.seeIndex [] := by
  intro real _ imm pc s see
  rw [(bindingB imm).dispatch real pc s see]
  rfl

theorem decodeAtConfiguredEl0 (real : Type) [SailReal real] (x : (BitVec 26)) (pc : Int) (s : State)
    (input : ReadyBtiStep.ExecutionConfig s.regs) (see : Register.SEE.get s.regs < form.seeIndex) :
    ∃ case ∈ spec.cases, case.ctx.Holds s.regs ∧
      __DecodeA64 (real := real) pc (encode x) s = (case.prog real x).run s :=
  ReadyBtiStep.chooseConfiguredCase decodeWithSee exec_eq real x pc s input see

end IsaWitness.Std.Forms.Branch.B


namespace IsaWitness.Std.Forms.Branch.BL

private theorem decodeWithSee : BtiStep.DecodeEq encode body form.seeIndex [] := by
  intro real _ imm pc s see
  rw [(bindingBL imm).dispatch real pc s see]
  rfl

theorem decodeAtConfiguredEl0 (real : Type) [SailReal real] (x : (BitVec 26)) (pc : Int) (s : State)
    (input : ReadyBtiStep.ExecutionConfig s.regs) (see : Register.SEE.get s.regs < form.seeIndex) :
    ∃ case ∈ spec.cases, case.ctx.Holds s.regs ∧
      __DecodeA64 (real := real) pc (encode x) s = (case.prog real x).run s :=
  ReadyBtiStep.chooseConfiguredCase decodeWithSee exec_eq real x pc s input see

end IsaWitness.Std.Forms.Branch.BL


namespace IsaWitness.Std.Forms.Branch.BCond

private theorem decodeWithSee : BtiStep.DecodeEq encode body form.seeIndex [] := by
  intro real _ x pc s see
  rw [(binding x).dispatch real pc s see]
  simp (config := {decide := true}) only [decode_b_cond_aarch64_instrs_branch_conditional_cond, body,
    BtiStep.bumpsState, List.foldl]
  all_goals rfl

theorem decodeAtConfiguredEl0 (real : Type) [SailReal real] (x : Fields) (pc : Int) (s : State)
    (input : ReadyBtiStep.ExecutionConfig s.regs) (see : Register.SEE.get s.regs < form.seeIndex) :
    ∃ case ∈ spec.cases, case.ctx.Holds s.regs ∧
      __DecodeA64 (real := real) pc (encode x) s = (case.prog real x).run s :=
  ReadyBtiStep.chooseConfiguredCase decodeWithSee exec_eq real x pc s input see

end IsaWitness.Std.Forms.Branch.BCond


namespace IsaWitness.Std.Forms.Branch.CBZ

private theorem decodeWithSee : BtiStep.DecodeEq encode body form.seeIndex [] := by
  intro real _ x pc s see
  rw [(binding x).dispatch real pc s see]
  rcases AddSubImm.bit1_cases x.sf with h | h <;>
    simp (config := {decide := true}) only [decode_cbz_aarch64_instrs_branch_conditional_compare, body, Compare.size, h, BitVec.reduceBEq,
      Bool.false_eq_true, ↓reduceIte, BtiStep.bumpsState, List.foldl, Sail.Int.toNatChecked,
      Int.toNat_natCast, Int.natCast_nonneg, Int.reduceToNat]
  all_goals rfl

theorem decodeAtConfiguredEl0 (real : Type) [SailReal real] (x : Fields) (pc : Int) (s : State)
    (input : ReadyBtiStep.ExecutionConfig s.regs) (see : Register.SEE.get s.regs < form.seeIndex) :
    ∃ case ∈ spec.cases, case.ctx.Holds s.regs ∧
      __DecodeA64 (real := real) pc (encode x) s = (case.prog real x).run s :=
  ReadyBtiStep.chooseConfiguredCase decodeWithSee exec_eq real x pc s input see

end IsaWitness.Std.Forms.Branch.CBZ


namespace IsaWitness.Std.Forms.Branch.CBNZ

private theorem decodeWithSee : BtiStep.DecodeEq encode body form.seeIndex [] := by
  intro real _ x pc s see
  rw [(binding x).dispatch real pc s see]
  rcases AddSubImm.bit1_cases x.sf with h | h <;>
    simp (config := {decide := true}) only [decode_cbnz_aarch64_instrs_branch_conditional_compare, body, Compare.size, h, BitVec.reduceBEq,
      Bool.false_eq_true, ↓reduceIte, BtiStep.bumpsState, List.foldl, Sail.Int.toNatChecked,
      Int.toNat_natCast, Int.natCast_nonneg, Int.reduceToNat]
  all_goals rfl

theorem decodeAtConfiguredEl0 (real : Type) [SailReal real] (x : Fields) (pc : Int) (s : State)
    (input : ReadyBtiStep.ExecutionConfig s.regs) (see : Register.SEE.get s.regs < form.seeIndex) :
    ∃ case ∈ spec.cases, case.ctx.Holds s.regs ∧
      __DecodeA64 (real := real) pc (encode x) s = (case.prog real x).run s :=
  ReadyBtiStep.chooseConfiguredCase decodeWithSee exec_eq real x pc s input see

end IsaWitness.Std.Forms.Branch.CBNZ


namespace IsaWitness.Std.Forms.Branch.TBZ

private theorem decodeWithSee : BtiStep.DecodeEq encode body form.seeIndex [] := by
  intro real _ x pc s see
  rw [(binding x).dispatch real pc s see]
  rcases AddSubImm.bit1_cases x.b5 with h | h <;>
    simp (config := {decide := true}) only [decode_tbz_aarch64_instrs_branch_conditional_test, body, Compare.size, BitTest.position, h, BitVec.reduceBEq,
      Bool.false_eq_true, ↓reduceIte, BtiStep.bumpsState, List.foldl, Sail.Int.toNatChecked,
      Int.toNat_natCast, Int.natCast_nonneg, Int.reduceToNat]
  all_goals rfl

theorem decodeAtConfiguredEl0 (real : Type) [SailReal real] (x : Fields) (pc : Int) (s : State)
    (input : ReadyBtiStep.ExecutionConfig s.regs) (see : Register.SEE.get s.regs < form.seeIndex) :
    ∃ case ∈ spec.cases, case.ctx.Holds s.regs ∧
      __DecodeA64 (real := real) pc (encode x) s = (case.prog real x).run s :=
  ReadyBtiStep.chooseConfiguredCase decodeWithSee exec_eq real x pc s input see

end IsaWitness.Std.Forms.Branch.TBZ


namespace IsaWitness.Std.Forms.Branch.TBNZ

private theorem decodeWithSee : BtiStep.DecodeEq encode body form.seeIndex [] := by
  intro real _ x pc s see
  rw [(binding x).dispatch real pc s see]
  rcases AddSubImm.bit1_cases x.b5 with h | h <;>
    simp (config := {decide := true}) only [decode_tbnz_aarch64_instrs_branch_conditional_test, body, Compare.size, BitTest.position, h, BitVec.reduceBEq,
      Bool.false_eq_true, ↓reduceIte, BtiStep.bumpsState, List.foldl, Sail.Int.toNatChecked,
      Int.toNat_natCast, Int.natCast_nonneg, Int.reduceToNat]
  all_goals rfl

theorem decodeAtConfiguredEl0 (real : Type) [SailReal real] (x : Fields) (pc : Int) (s : State)
    (input : ReadyBtiStep.ExecutionConfig s.regs) (see : Register.SEE.get s.regs < form.seeIndex) :
    ∃ case ∈ spec.cases, case.ctx.Holds s.regs ∧
      __DecodeA64 (real := real) pc (encode x) s = (case.prog real x).run s :=
  ReadyBtiStep.chooseConfiguredCase decodeWithSee exec_eq real x pc s input see

end IsaWitness.Std.Forms.Branch.TBNZ


namespace IsaWitness.Std.Forms.Branch.BR

private theorem decodeWithSee : BtiStep.DecodeEq encode body form.seeIndex [4007] := by
  intro real _ x pc s see
  rw [(binding x).dispatch real pc s see]
  simp (config := {decide := true}) only [decode_br_aarch64_instrs_branch_unconditional_register, body, undefined_BranchType,
    internal_pick_at, PreSail.internal_pick_at, PreSail.chooseAt, PreSail.occLabel,
    modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, get, getThe, MonadStateOf.get, EStateM.get,
    BitVec.reduceBEq, ↓reduceIte, Bool.false_and,
    Sail.Int.toNatChecked, Int.toNat_natCast, Int.natCast_nonneg,
    bind, EStateM.bind, pure, EStateM.pure, BtiStep.bumpsState, List.foldl, bumpState]
  all_goals rfl

theorem decodeAtConfiguredEl0 (real : Type) [SailReal real] (x : Fields) (pc : Int) (s : State)
    (input : ReadyBtiStep.ExecutionConfig s.regs) (see : Register.SEE.get s.regs < form.seeIndex) :
    ∃ case ∈ spec.cases, case.ctx.Holds s.regs ∧
      __DecodeA64 (real := real) pc (encode x) s = (case.prog real x).run s :=
  ReadyBtiStep.chooseConfiguredCase decodeWithSee exec_eq real x pc s input see

end IsaWitness.Std.Forms.Branch.BR


namespace IsaWitness.Std.Forms.Branch.BLR

private theorem decodeWithSee : BtiStep.DecodeEq encode body form.seeIndex [4005] := by
  intro real _ x pc s see
  rw [(binding x).dispatch real pc s see]
  simp (config := {decide := true}) only [decode_blr_aarch64_instrs_branch_unconditional_register, body, undefined_BranchType,
    internal_pick_at, PreSail.internal_pick_at, PreSail.chooseAt, PreSail.occLabel,
    modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, get, getThe, MonadStateOf.get, EStateM.get,
    BitVec.reduceBEq, ↓reduceIte, Bool.false_and,
    Sail.Int.toNatChecked, Int.toNat_natCast, Int.natCast_nonneg,
    bind, EStateM.bind, pure, EStateM.pure, BtiStep.bumpsState, List.foldl, bumpState]
  all_goals rfl

theorem decodeAtConfiguredEl0 (real : Type) [SailReal real] (x : Fields) (pc : Int) (s : State)
    (input : ReadyBtiStep.ExecutionConfig s.regs) (see : Register.SEE.get s.regs < form.seeIndex) :
    ∃ case ∈ spec.cases, case.ctx.Holds s.regs ∧
      __DecodeA64 (real := real) pc (encode x) s = (case.prog real x).run s :=
  ReadyBtiStep.chooseConfiguredCase decodeWithSee exec_eq real x pc s input see

end IsaWitness.Std.Forms.Branch.BLR

end
