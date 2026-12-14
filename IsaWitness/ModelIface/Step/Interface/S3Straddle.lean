/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.Vocab
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Regime IsaWitness.Std.Mem
open IsaWitness.Std.Translate IsaWitness.Std.UserView

namespace IsaWitness.ModelIface.Step.S3Straddle
set_option autoImplicit false

/-- [F] (D903): Step-layer straddle, BigEndian, and register-only debug helpers for `S3V2`. -/
class Facts : Prop where
  el0_regime_e0pd1 : ∀ {s : State} {reg : Regime},
    featureAt s.regs .FEAT_RME = false →
    Translate.runVal (TranslationRegime EL0) s = some reg →
    EL0E0pd1 s.regs →
    featureAt s.regs .FEAT_E0PD = true ∧
      (reg = .Regime_EL20 → _get_TCR_EL2_Type_E0PD1 (Register.TCR_EL2.get s.regs) = 1#1) ∧
      (reg = .Regime_EL10 → _get_TCR_EL1_Type_E0PD1 (Register.TCR_EL1.get s.regs) = 1#1)
  bigEndian_eq_of_regs : ∀ (acctype : AccessType),
    (acctype == .AccessType_NV2) = false →
    ∀ {s t : State},
      t.regs.PSTATE.EL = 0#2 → t.regs.PSTATE.nRW = 0#1 →
      noAArch32Above t.regs → featureAt t.regs .FEAT_AA64EL0 = true →
      s.regs.PSTATE.EL = 0#2 → s.regs.PSTATE.nRW = 0#1 →
      s.regs.FeatureImpl = t.regs.FeatureImpl →
      Register.HCR_EL2.get s.regs = Register.HCR_EL2.get t.regs →
      Register.SCR_EL3.get s.regs = Register.SCR_EL3.get t.regs →
      Register.SCTLR_EL1.get s.regs = Register.SCTLR_EL1.get t.regs →
      Register.SCTLR_EL2.get s.regs = Register.SCTLR_EL2.get t.regs →
      Translate.runVal (BigEndian acctype) t = Translate.runVal (BigEndian acctype) s
  el0_scope_debug_of_regs : ∀ {s t : State}, t.regs = s.regs →
    Debug.UserCtx s → Debug.Off s →
    featureAt s.regs .FEAT_RME = false → security0 s.regs = .SS_NonSecure →
    (∃ g, runVal (AArch64_GenerateDebugExceptions ()) t = some g ∧
        (g = false ∨ _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get t.regs) = 0#1)) ∧
      runVal (HaltOnBreakpointOrWatchpoint ()) t = some false

end IsaWitness.ModelIface.Step.S3Straddle
