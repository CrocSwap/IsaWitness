/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.MsrHelpers
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.Retry
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.VectorResultNoME
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.RangeFold
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.RangeFold.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLengthQuery
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLengthQuery.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdVectorStore
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdVectorStore.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnable
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnable.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnableModel
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnableModel.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorHalves.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorLanes.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorResult.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.BtiEffects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.BtiEffects.Defs
public import IsaWitness.Arch.Interface.UserView
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.TakeException
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.A64EL0
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! EL0 preservation (`A64EL0OK`, `KeepsBtt`, `ResultOK`) and SEE-retry characterization for the
5 SIMD shift release roots (`shl`, `shrn`, `sshll`, `ushll`, `ushr`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure
open IsaWitness.Std.Forms.VectorArithmetic IsaWitness.Std.Forms.VectorPermute
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.SimdReg
    IsaWitness.Std.VectorEnable

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option Elab.async false

theorem KAAuto.ArmFull.Functions.AArch64_TakeException
    (target_el : BitVec 2) (except : ExceptionRecord) (preferred_exception_return : BitVec 64)
    (vect_offset : Int) :
    KeepsA64EL0
        (_root_.ArmFull.Functions.AArch64_TakeException target_el except preferred_exception_return
         vect_offset) :=
  ka_takeException target_el except preferred_exception_return vect_offset

theorem KAAuto.ArmFull.Functions.HaveBTIExt (u : Unit) :
    KeepsA64EL0 (_root_.ArmFull.Functions.HaveBTIExt u) := by
  unfold _root_.ArmFull.Functions.HaveBTIExt; ka_steps_no_unfold

theorem KAAuto.ArmFull.Functions.HaveSME (u : Unit) :
    KeepsA64EL0 (_root_.ArmFull.Functions.HaveSME u) := by
  unfold _root_.ArmFull.Functions.HaveSME; ka_steps_no_unfold

theorem KAAuto.ArmFull.Functions.HaveSMEFullA64 (u : Unit) :
    KeepsA64EL0 (_root_.ArmFull.Functions.HaveSMEFullA64 u) := by
  unfold _root_.ArmFull.Functions.HaveSMEFullA64; ka_steps_no_unfold

theorem KAAuto.ArmFull.Functions.IsFullA64Enabled (u : Unit) :
    KeepsA64EL0 (_root_.ArmFull.Functions.IsFullA64Enabled u) := by
  unfold _root_.ArmFull.Functions.IsFullA64Enabled; ka_steps_no_unfold

theorem KAAuto.ArmFull.Functions.AArch64_BranchTargetException (vaddress : BitVec 52) :
    KeepsA64EL0 (_root_.ArmFull.Functions.AArch64_BranchTargetException vaddress) := by
  unfold _root_.ArmFull.Functions.AArch64_BranchTargetException; ka_steps_no_unfold

theorem KAAuto.ArmFull.Functions.BranchTargetCheck (u : Unit) :
    KeepsA64EL0 (_root_.ArmFull.Functions.BranchTargetCheck u) := by
  unfold _root_.ArmFull.Functions.BranchTargetCheck; ka_steps_no_unfold

theorem KAAuto.ArmFull.Functions.__ArmCertEndOfDecode (u : Unit) :
    KeepsA64EL0 (_root_.ArmFull.Functions.__ArmCertEndOfDecode u) := by
  unfold _root_.ArmFull.Functions.__ArmCertEndOfDecode; ka_steps_no_unfold

theorem KAAuto.ArmFull.Functions.AArch64_AdvSIMDFPAccessTrap (target_el : BitVec 2) :
    KeepsA64EL0 (_root_.ArmFull.Functions.AArch64_AdvSIMDFPAccessTrap target_el) := by
  unfold _root_.ArmFull.Functions.AArch64_AdvSIMDFPAccessTrap; ka_steps_no_unfold

theorem KAAuto.ArmFull.Functions.SMEAccessTrap (et : SMEExceptionType) (target_el : BitVec 2) :
    KeepsA64EL0 (_root_.ArmFull.Functions.SMEAccessTrap et target_el) := by
  unfold _root_.ArmFull.Functions.SMEAccessTrap; ka_steps_no_unfold

theorem KAAuto.ArmFull.Functions.EL3SDDUndefPriority (u : Unit) :
    KeepsA64EL0 (_root_.ArmFull.Functions.EL3SDDUndefPriority u) := by
  unfold _root_.ArmFull.Functions.EL3SDDUndefPriority; ka_steps_no_unfold

theorem KAAuto.ArmFull.Functions.EL3SDDUndef (u : Unit) :
    KeepsA64EL0 (_root_.ArmFull.Functions.EL3SDDUndef u) := by
  unfold _root_.ArmFull.Functions.EL3SDDUndef; ka_steps_no_unfold

private theorem bv2_cases (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  rcases x with ⟨⟨v, hv⟩⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr rfl))

theorem KAAuto.ArmFull.Functions.AArch64_CheckFPAdvSIMDTrap (u : Unit) :
    KeepsA64EL0 (_root_.ArmFull.Functions.AArch64_CheckFPAdvSIMDTrap u) := by
  unfold _root_.ArmFull.Functions.AArch64_CheckFPAdvSIMDTrap
  ka_steps_no_unfold
  all_goals (
    rename_i tf
    rcases bv2_cases ⟨tf⟩ with h | h | h | h <;> rw [h] <;> ka_steps_no_unfold)

theorem KAAuto.ArmFull.Functions.AArch64_CheckFPEnabled (u : Unit) :
    KeepsA64EL0 (_root_.ArmFull.Functions.AArch64_CheckFPEnabled u) := by
  unfold _root_.ArmFull.Functions.AArch64_CheckFPEnabled
  ka_steps_no_unfold
  all_goals (
    rename_i tf
    rcases bv2_cases ⟨tf⟩ with h | h | h | h <;> rw [h] <;> ka_steps_no_unfold)

theorem KAAuto.ArmFull.Functions.AArch64_CheckFPAdvSIMDEnabled (u : Unit) :
    KeepsA64EL0 (_root_.ArmFull.Functions.AArch64_CheckFPAdvSIMDEnabled u) := by
  unfold _root_.ArmFull.Functions.AArch64_CheckFPAdvSIMDEnabled
  ka_steps_no_unfold
  all_goals (
    rename_i tf
    rcases bv2_cases ⟨tf⟩ with h | h | h | h <;> rw [h] <;> ka_steps_no_unfold)

theorem KAAuto.ArmFull.Functions.CheckFPAdvSIMDEnabled64 (u : Unit) :
    KeepsA64EL0 (_root_.ArmFull.Functions.CheckFPAdvSIMDEnabled64 u) := by
  unfold _root_.ArmFull.Functions.CheckFPAdvSIMDEnabled64; ka_steps_no_unfold

private theorem noOk_bind_r {α β : Type} {x : SailM α} {k : α → SailM β}
    (hk : ∀ a, NoOk (k a)) : NoOk (x >>= k) := by
  intro s b t h
  change EStateM.bind x k s = .ok b t at h
  cases ox : x s with
  | error e u => simp only [EStateM.bind, ox] at h; cases h
  | ok a u => simp only [EStateM.bind, ox] at h; exact hk a u b t h

/-- `AArch64_BranchTargetException` always unwinds via `AArch64_TakeException` and never returns
    `.ok`. -/
theorem branchTargetException_noOk (vaddress : BitVec 52) :
    NoOk (AArch64_BranchTargetException vaddress) := by
  unfold AArch64_BranchTargetException
  refine noOk_bind_r fun _ => noOk_bind_r fun _ => noOk_bind_r fun _ =>
    noOk_bind_r fun _ => noOk_bind_r fun target_el => takeException_noOk target_el _ _ _

/-- When `immh = 0#4`, `decode_shl_advsimd` immediately throws `Error_See "asimdimm"` without
    changing state. -/
theorem decode_shl_advsimd_see (Rd Rn : BitVec 5) (immb : BitVec 3) (Q : BitVec 1) (s : State) :
    decode_shl_advsimd_aarch64_instrs_vector_shift_left_simd Rd Rn immb 0#4 Q s =
      .error (.User (.Error_See "asimdimm")) s := by
  simp only [decode_shl_advsimd_aarch64_instrs_vector_shift_left_simd, BitVec.reduceBEq, ite_true,
    bind, EStateM.bind, ArmFull.sailThrow, PreSail.sailThrow, EStateM.throw]

/-- When `immh = 0#4`, `decode_shrn_advsimd` immediately throws `Error_See "asimdimm"` without
    changing state. -/
theorem decode_shrn_advsimd_see (Rd Rn : BitVec 5) (op : BitVec 1) (immb : BitVec 3) (Q : BitVec 1)
    (s : State) :
    decode_shrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical Rd Rn op immb 0#4 Q s =
      .error (.User (.Error_See "asimdimm")) s := by
  simp only [decode_shrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical,
             BitVec.reduceBEq, ite_true,
    bind, EStateM.bind, ArmFull.sailThrow, PreSail.sailThrow, EStateM.throw]

/-- When `immh = 0#4`, `decode_sshll_advsimd` immediately throws `Error_See "asimdimm"` without
    changing state. -/
theorem decode_sshll_advsimd_see (Rd Rn : BitVec 5) (immb : BitVec 3) (U Q : BitVec 1) (s : State) :
    decode_sshll_advsimd_aarch64_instrs_vector_shift_left_long Rd Rn immb 0#4 U Q s =
      .error (.User (.Error_See "asimdimm")) s := by
  simp only [decode_sshll_advsimd_aarch64_instrs_vector_shift_left_long, BitVec.reduceBEq, ite_true,
    bind, EStateM.bind, ArmFull.sailThrow, PreSail.sailThrow, EStateM.throw]

/-- When `immh = 0#4`, `decode_ushll_advsimd` immediately throws `Error_See "asimdimm"` without
    changing state. -/
theorem decode_ushll_advsimd_see (Rd Rn : BitVec 5) (immb : BitVec 3) (U Q : BitVec 1) (s : State) :
    decode_ushll_advsimd_aarch64_instrs_vector_shift_left_long Rd Rn immb 0#4 U Q s =
      .error (.User (.Error_See "asimdimm")) s := by
  simp only [decode_ushll_advsimd_aarch64_instrs_vector_shift_left_long, BitVec.reduceBEq, ite_true,
    bind, EStateM.bind, ArmFull.sailThrow, PreSail.sailThrow, EStateM.throw]

/-- When `immh = 0#4`, `decode_ushr_advsimd` immediately throws `Error_See "asimdimm"` without
    changing state. -/
theorem decode_ushr_advsimd_see (Rd Rn : BitVec 5) (o0 o1 : BitVec 1) (immb : BitVec 3)
    (U Q : BitVec 1) (s : State) :
    decode_ushr_advsimd_aarch64_instrs_vector_shift_right_simd Rd Rn o0 o1 immb 0#4 U Q s =
      .error (.User (.Error_See "asimdimm")) s := by
  simp only [decode_ushr_advsimd_aarch64_instrs_vector_shift_right_simd, BitVec.reduceBEq, ite_true,
    bind, EStateM.bind, ArmFull.sailThrow, PreSail.sailThrow, EStateM.throw]

private theorem storeWith_a64EL0 {n : Nat} (dst : Fin 32) (value : Regs → BitVec n)
    (vlen : Regs → Int) (s : State) (h0 : AtEL0 s) (hn : s.regs.PSTATE.nRW = 0#1) :
    A64EL0OK ((storeWith dst (fun u => value u.regs) vlen).run s) := by
  obtain ⟨pick, actual⟩ := undef_pure .bool trivial (nextLabel 514 s) (bumpState 514 s)
  simp only [storeWith, Prog.run_choose, actual, A64EL0OK]
  exact ⟨h0, hn⟩

theorem writeV_a64EL0 {n : Nat} (dst : Fin 32) (value : Regs → BitVec n)
    (s : State) (h0 : AtEL0 s) (hn : s.regs.PSTATE.nRW = 0#1) :
    A64EL0OK ((writeV dst value).run s) := by
  simp only [writeV, testRegs, Prog.run_test]
  split
  · rw [lengthSetup_run, askEnabled_run]
    have hregs :
        (BtiStep.bumpsState (activePlan (BtiStep.bumpsState (lengthSites true s.regs) s).regs).snd
        (BtiStep.bumpsState (lengthSites true s.regs) s)).regs = s.regs := by
      rw [BtiStep.bumpsState_regs, BtiStep.bumpsState_regs]
    exact storeWith_a64EL0 _ _ _ _ ⟨hregs.symm ▸ h0.1, hregs.symm ▸ h0.2⟩ (hregs.symm ▸ hn)
  · rw [lengthSetup_run, askEnabled_run]
    have hregs :
        (BtiStep.bumpsState (activePlan (BtiStep.bumpsState (lengthSites false s.regs) s).regs).snd
        (BtiStep.bumpsState (lengthSites false s.regs) s)).regs = s.regs := by
      rw [BtiStep.bumpsState_regs, BtiStep.bumpsState_regs]
    exact storeWith_a64EL0 _ _ _ _ ⟨hregs.symm ▸ h0.1, hregs.symm ▸ h0.2⟩ (hregs.symm ▸ hn)

theorem vectorProgram_a64EL0 {n : Nat} (sites : List Nat) (dst : Fin 32)
    (value : Regs → BitVec n) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (h0 : AtEL0 s) (hn : s.regs.PSTATE.nRW = 0#1) :
    A64EL0OK ((VectorResult.prog sites dst value).run s) := by
  have exactRun := checkAdvSimd_run (BtiStep.bumps sites (writeV dst value)) s
    cfg.el0 cfg.noAArch32Above cfg.aa64el0
  have hchk := KAAuto.ArmFull.Functions.AArch64_CheckFPAdvSIMDEnabled () s h0 hn
  rw [VectorResult.prog, ← exactRun]
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t =>
    rw [checked] at hchk
    cases e <;> simpa only [EStateM.bind, checked, A64EL0OK] using hchk
  | ok _ t =>
    rw [checked] at hchk
    simp only [EStateM.bind, checked, BtiStep.run_bumps]
    have hregs : (BtiStep.bumpsState sites t).regs = t.regs := BtiStep.bumpsState_regs sites t
    exact writeV_a64EL0 dst value (BtiStep.bumpsState sites t)
      ⟨hregs.symm ▸ hchk.1.1, hregs.symm ▸ hchk.1.2⟩ (hregs.symm ▸ hchk.2)

theorem pairSpec_a64EL0 {F : Type} {wide : F → Bool}
    (selected : (x : F) → Option (Layout (wide x)))
    (dst : F → Fin 32) (width : (x : F) → Layout (wide x) → Nat)
    (sites : (x : F) → Layout (wide x) → List Nat)
    (value : (x : F) → (l : Layout (wide x)) → Regs → BitVec (width x l))
    (reads : ∀ x l, ReadsRegs VectorResult.reads (value x l))
    (x : F) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (h0 : AtEL0 s) (hn : s.regs.PSTATE.nRW = 0#1) :
    A64EL0OK (((PairSpec.exec selected dst width sites value reads).prog x).run s) := by
  simp only [PairSpec.exec]
  cases selected x with
  | none =>
    simp only [Prog.run_raise, A64EL0OK]
    exact ⟨Or.inl h0.1, h0.2⟩
  | some l =>
    exact vectorProgram_a64EL0 (sites x l) (dst x) (value x l) s cfg h0 hn

theorem rangedBtiStep_a64EL0 {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {model : F → SailM Unit} {exec : BtiStep.ExecSpec F}
    (dispatch : RangedBtiStep.DecodeEq encode model form [])
    (execEq : ReadyBtiStep.ExecEq model exec)
    (x : F) (s : State) (ready : UserReady form s) (step : StepReady s)
    (bodyOK : ∀ t, ReadyBtiStep.ExecutionConfig t.regs → AtEL0 t → t.regs.PSTATE.nRW = 0#1 →
      A64EL0OK ((exec.prog x).run t)) :
    A64EL0OK ((__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) (encode x) : SailM Unit) s) :=
        by
  have hsplit := decodeA64_bti_outcome_at (sites := []) x s ready (dispatch real x _ s ready)
  let after : State := BtiStep.bumpsState []
      { s with regs := Register.SEE.set form.seeIndex s.regs }
  have hregs : after.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs [] _
  have h0 : AtEL0 after := ⟨hregs.symm ▸ step.user.el0, hregs.symm ▸ step.btt⟩
  have hn : after.regs.PSTATE.nRW = 0#1 := hregs.symm ▸ step.user.aarch64
  have hcfg : ReadyBtiStep.ExecutionConfig after.regs :=
    ReadyBtiStep.preparedConfig ready form.seeIndex []
  rcases hsplit with ⟨_, heq⟩ | ⟨_, _, heq⟩
  · rw [heq, execEq x after hcfg]
    exact bodyOK after hcfg h0 hn
  · rw [heq]
    change A64EL0OK (EStateM.bind (AArch64_BranchTargetException (pcBits after)) (fun _ => model x)
                     after)
    have hbte := KAAuto.ArmFull.Functions.AArch64_BranchTargetException (pcBits after) after h0 hn
    cases oe : AArch64_BranchTargetException (pcBits after) after with
    | error e t =>
      rw [oe] at hbte
      cases e <;> simpa only [EStateM.bind, oe, A64EL0OK] using hbte
    | ok a t =>
      exact absurd oe (branchTargetException_noOk (pcBits after) after a t)

theorem shlVector_decodeA64_a64EL0 {real : Type} [SailReal real] (x : ShlVector.Fields) (s : State)
    (ready : UserReady ShlVector.form s) (step : StepReady s) :
    A64EL0OK ((__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) (ShlVector.encode x) : SailM
               Unit) s) :=
  rangedBtiStep_a64EL0 ShlVector.decode_eq ShlVector.exec_eq x s ready step fun t cfg h0 hn =>
    pairSpec_a64EL0 _ _ _ _ _ _ x t cfg h0 hn

theorem shrn_decodeA64_a64EL0 {real : Type} [SailReal real] (x : Shrn.Fields) (s : State)
    (ready : UserReady Shrn.form s) (step : StepReady s) :
    A64EL0OK ((__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) (Shrn.encode x) : SailM Unit) s)
        :=
  rangedBtiStep_a64EL0 Shrn.decode_eq Shrn.exec_eq x s ready step fun t cfg h0 hn =>
    pairSpec_a64EL0 _ _ _ _ _ _ x t cfg h0 hn

theorem sshll_decodeA64_a64EL0 {real : Type} [SailReal real] (x : Sshll.Fields) (s : State)
    (ready : UserReady Sshll.form s) (step : StepReady s) :
    A64EL0OK ((__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) (Sshll.encode x) : SailM Unit)
              s) :=
  rangedBtiStep_a64EL0 Sshll.decode_eq Sshll.exec_eq x s ready step fun t cfg h0 hn =>
    pairSpec_a64EL0 _ _ _ _ _ _ x t cfg h0 hn

theorem ushll_decodeA64_a64EL0 {real : Type} [SailReal real] (x : Ushll.Fields) (s : State)
    (ready : UserReady Ushll.form s) (step : StepReady s) :
    A64EL0OK ((__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) (Ushll.encode x) : SailM Unit)
              s) :=
  rangedBtiStep_a64EL0 Ushll.decode_eq Ushll.exec_eq x s ready step fun t cfg h0 hn =>
    pairSpec_a64EL0 _ _ _ _ _ _ x t cfg h0 hn

theorem ushrScalar_decodeA64_a64EL0 {real : Type} [SailReal real] (x : UshrScalar.Fields)
    (s : State)
    (ready : UserReady UshrScalar.form s) (step : StepReady s) :
    A64EL0OK ((__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) (UshrScalar.encode x) : SailM
               Unit) s) :=
  rangedBtiStep_a64EL0 UshrScalar.decode_eq UshrScalar.exec_eq x s ready step fun t cfg h0 hn => by
    simp only [UshrScalar.exec]
    split
    · exact vectorProgram_a64EL0 _ _ _ t cfg h0 hn
    · simp only [Prog.run_raise, A64EL0OK]; exact ⟨Or.inl h0.1, h0.2⟩

theorem ushrVector_decodeA64_a64EL0 {real : Type} [SailReal real] (x : UshrVector.Fields)
    (s : State)
    (ready : UserReady UshrVector.form s) (step : StepReady s) :
    A64EL0OK ((__DecodeA64 (real := real) (BitVec.toNat s.regs._PC) (UshrVector.encode x) : SailM
               Unit) s) :=
  rangedBtiStep_a64EL0 UshrVector.decode_eq UshrVector.exec_eq x s ready step fun t cfg h0 hn => by
    simp only [UshrVector.exec]
    split
    · exact vectorProgram_a64EL0 _ _ _ t cfg h0 hn
    · simp only [Prog.run_raise, A64EL0OK]; exact ⟨Or.inl h0.1, h0.2⟩


end IsaWitness.Std.UserView.Decode
end
