/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.Memory.Internal.AtomicReads
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-!
# LOAD/STORE kit: Feature-gated memory step helpers (`MemFeatureGate`)

Provides:
* `featGuardProg` / `featGuardProg_reads` / `featGuard_run` + `MemFeatureGate.spec_step` for
    feature-gated
  memory forms without pre-EOD draws (`CAS*`, `SWP*`).
* `lseBumpEodProg` / `lseBumpEodProg_reads` / `lseBumpEod_run` for `FEAT_LSE`-gated memory forms
    that
  draw a dead site (`4368`) before `__ArmCertEndOfDecode ()` on the enabled path
      (`LDADD*`..`LDUMIN*`),
  consuming `EodCases.spec` directly.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.BtiStep IsaWitness.Std.MemStep IsaWitness.Std.FeatureGate
    IsaWitness.Std.EodCases
open IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.AtomicReads
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit.MemFeatureGate

variable {F : Type}

/-- Feature-guarded program: if `featureAt s.regs feat` run `p`, else raise `Error_Undefined`. -/
@[expose]
def featGuardProg (feat : Feature) (p : Prog) : Prog :=
  .test (fun s => featureAt s.regs feat) p (.raise fun _ => .Error_Undefined ())

/-- `FEAT_LSE`-gated program with a pre-EOD dead draw `site` on the enabled branch
    (`LDADD*`..`LDUMIN*`). -/
@[expose]
def lseBumpEodProg (bti : Bool) (site : Nat) (p : Prog) : Prog :=
  .test (fun s => featureAt s.regs .FEAT_LSE)
    (.bump site (eodW bti p))
    (eodW bti (.raise fun _ => .Error_Undefined ()))

end IsaWitness.Std.LdstKit.MemFeatureGate
