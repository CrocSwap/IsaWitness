/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Form
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.Branch.GcsPlan.Defs` that ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.Forms.Branch
open ArmFull ArmFull.Functions Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option maxRecDepth 2048
set_option linter.unusedSimpArgs false
def pcrSelected (r : Regs) : Bool :=
  _get_GCSCRE0_EL1_Type_PCRSEL (Register.GCSCRE0_EL1.get r) == 1#1

def gcsSelected (r : Regs) : Bool := featureAt r .FEAT_GCS && pcrSelected r

def blockedAtEL3 (r : Regs) : Bool :=
  hasEL3 r && (_get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get r) == 0#1)

def hcrxAvailable (r : Regs) : Bool :=
  featureAt r .FEAT_HCX &&
    !(hasEL3 r && (_get_SCR_EL3_Type_HXEn (Register.SCR_EL3.get r) == 0#1))

def el2ChecksGcs (r : Regs) : Bool := el2At r && !hostBits r

def gcsPushAt (r : Regs) : Bool :=
  gcsSelected r && !blockedAtEL3 r &&
    (!el2ChecksGcs r ||
      (hcrxAvailable r && !(_get_HCRX_EL2_Type_GCSEn (Register.HCRX_EL2.get r) == 0#1)))

end IsaWitness.Std.Forms.Branch
