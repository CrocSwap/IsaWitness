/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.Arch.Interface.Exception.EntryFps
public import IsaWitness.Arch.Interface.Exception.Iesb
public import IsaWitness.Arch.Interface.Exception.SveRestore
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Props
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public section
noncomputable section

/-! Signed text (vocabulary.lean.txt, section IsaWitness.Std.Arch.Exception.Defs.EntryLiveness);
  body verbatim (D593). Re-rooted per NAMEMAP (D591/D592). -/

namespace IsaWitness.Std.Exception
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Exception.Iesb IsaWitness.Std.Mem
open IsaWitness.Std.UserView.LocAlg
open IsaWitness.ModelIface.Model

/-- The implementation facts used by the AArch64 entry success proof. -/
def EntryLivenessConfig (r : Regs) : Prop :=
  featureAt r .FEAT_AA64EL0 = true ∧ featureAt r .FEAT_AA32EL0 = false ∧ noAArch32Above r ∧
    featureAt r .FEAT_SME = false ∧ featureAt r .FEAT_RME = false ∧ featureAt r .FEAT_PFAR = false ∧
    featureAt r .FEAT_BRBE = false ∧ featureAt r .FEAT_GCS = false ∧
        ImplementationParametersWellFormed r


end IsaWitness.Std.Exception
