/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.Entry

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! Feature queries reached by exception entry and return: each is `featureAt` and leaves the state
  unchanged. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false

theorem isFeatureImplemented_query (f : Feature) (s : State) :
    Query (IsFeatureImplemented f) s (featureAt s.regs f) := by
  simp only [Query, IsFeatureImplemented, featureAt, bind, EStateM.bind, readReg, PreSail.readReg,
      pure,
    EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get]
  rfl

@[simp] theorem isFeatureImplemented_run (f : Feature) (s : State) :
    IsFeatureImplemented f s = .ok (featureAt s.regs f) s := isFeatureImplemented_query f s

theorem haveBTIExt_query (s : State) : Query (HaveBTIExt ()) s (featureAt s.regs .FEAT_BTI) :=
  isFeatureImplemented_query _ s

set_option maxHeartbeats 200000 in
theorem usingAArch32_false (s : State) (h : s.regs.PSTATE.nRW = 0#1)
    (cap : featureAt s.regs .FEAT_AA64EL0 || featureAt s.regs .FEAT_AA64EL1 || featureAt s.regs
        .FEAT_AA64EL2 ||
      featureAt s.regs .FEAT_AA64EL3) : Query (UsingAArch32 ()) s false := by
  have hp : (Register.PSTATE.get s.regs).nRW = 0#1 := h
  rcases h0 : featureAt s.regs .FEAT_AA32EL0 <;> rcases h1 : featureAt s.regs .FEAT_AA64EL0 <;>
    rcases h2 : featureAt s.regs .FEAT_AA64EL1 <;> rcases h3 : featureAt s.regs .FEAT_AA64EL2 <;>
    rcases h4 : featureAt s.regs .FEAT_AA64EL3 <;> simp only [h1, h2, h3, h4, Bool.or_false,
        Bool.or_true, Bool.false_eq_true] at cap <;>
    simp [Query, UsingAArch32, HaveAArch32, HaveAArch64, bind, EStateM.bind, readReg,
        PreSail.readReg, pure,
      EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get, ArmFull.assert, PreSail.assert,
      isFeatureImplemented_run, hp, h, h0, h1, h2, h3, h4]

end IsaWitness.Std.Exception
