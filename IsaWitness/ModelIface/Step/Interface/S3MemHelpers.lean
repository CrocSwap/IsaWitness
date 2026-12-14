/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Mem IsaWitness.Std.Translate
open IsaWitness.Std.UserView

namespace IsaWitness.ModelIface.Step.S3MemHelpers
set_option autoImplicit false

/-- [F] (D903): Step-layer memory/scope helper facts for `Cycle.Proof.S3V2`. -/
class Facts : Prop where
  el0_scope_debug : ∀ {s : State} (u : Debug.UserCtx s) (off : Debug.Off s)
    (noRme : featureAt s.regs .FEAT_RME = false) (sec : security0 s.regs = .SS_NonSecure),
    (∃ g, runVal (AArch64_GenerateDebugExceptions ()) s = some g ∧
        (g = false ∨ _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)) ∧
      runVal (HaltOnBreakpointOrWatchpoint ()) s = some false
  alignmentEnforced_of_regime : ∀ {t : State} {reg : Regime}
    (hEL : t.regs.PSTATE.EL = 0#2) (h32 : noAArch32Above t.regs)
    (hv1 : isV1Regime reg = true) (hReg : runVal (TranslationRegime EL0) t = some reg),
    runVal (AlignmentEnforced ()) t =
      some (if reg == .Regime_EL20 then
        _get_SCTLR_EL2_Type_A (Register.SCTLR_EL2.get t.regs) == 1#1
      else
        _get_SCTLR_EL1_Type_A (Register.SCTLR_EL1.get t.regs) == 1#1)
  monitorSet_ready : ∀ {s : State}, CycleExecReady s →
    CycleExecReady {s with regs := Register.__ExclusiveMonitorSet.set true s.regs}
  monitorSet_cfgAt : ∀ (s : State) (va : BitVec 64),
    Translate.cfgAt {s with regs := Register.__ExclusiveMonitorSet.set true s.regs} va =
      Translate.cfgAt s va

end IsaWitness.ModelIface.Step.S3MemHelpers
