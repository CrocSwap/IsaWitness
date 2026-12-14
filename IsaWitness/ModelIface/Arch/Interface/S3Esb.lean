/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.Arch.Interface.Translate.View

@[expose] public noncomputable section

namespace IsaWitness.ModelIface.Arch.S3Esb
open IsaWitness.ModelIface.Model

/-- Closed interface for the ESB hint run at EL0 under the ESB-scoped field. -/
class Facts : Prop where
  esb_hint_run :
    ∀ {u : IsaWitness.Std.State},
      IsaWitness.Std.Debug.UserCtx u →
      IsaWitness.Std.Debug.Off u →
      IsaWitness.Std.featureAt u.regs .FEAT_RME = false →
      IsaWitness.Std.featureAt u.regs .FEAT_NMI = false →
      IsaWitness.Std.featureAt u.regs .FEAT_TME = false →
      (Register.PSTATE.get u.regs).A = 0#1 →
      (IsaWitness.Std.SimdAccess.el2At u.regs &&
        _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get u.regs) == 0#1 &&
        _get_HCR_EL2_Type_AMO (Register.HCR_EL2.get u.regs) == 1#1 &&
        _get_HCR_EL2_Type_VSE (Register.HCR_EL2.get u.regs) == 1#1) = false →
      _get_EDSCR_Type_INTdis (Register._EDSCR.get u.regs) = 0#2 →
      ∃ t, execute_aarch64_instrs_system_hints .SystemHintOp_ESB u = .ok () t ∧
        t.regs = u.regs ∧ t.mem = u.mem ∧ t.tags = u.tags ∧ t.events = u.events
  cfgAt_regs_only :
    ∀ (s t : IsaWitness.Std.State) (va : BitVec 64),
      t.regs = s.regs → IsaWitness.Std.Translate.cfgAt t va = IsaWitness.Std.Translate.cfgAt s va

end IsaWitness.ModelIface.Arch.S3Esb
