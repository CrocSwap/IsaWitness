/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import
  IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.AArch64_S1Enabled
public import
    IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.AArch64_GetS1TTWParams
public import
  IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.AArch64_S1MinTxSZ
public import
  IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.AArch64_MaxTxSZ
public import
    IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.AArch64_S1TxSZFaults
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.HaveTME
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.HaveSVE
public import
    IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.AArch64_S1HasAlignmentFault
public import
    IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.AArch64_S1CheckPermissions
public import
    IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.AArch64_SettingAccessFlagPermitted
public import
    IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.AArch64_SettingDirtyStatePermitted
public import
    IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.AArch64_S1ICacheEnabled
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.HaveMTE2Ext
public import
    IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.ConstrainUnpredictableBool
public import
    IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.CreateAddressDescriptor
public import
    IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.AArch64_S1OutputMECID
public import
    IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.undefined_AccessDescriptor
public import
  IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.undefined_TLBLine
public import
  IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.undefined_TTWState
public import
    IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.undefined_MemoryAttributes
public import
  IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.AArch64_S1Walk
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.S1TLBLookup
public import
  IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.TranslationRegime
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.NoFault__1
public import
    IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.CreateFaultyAddressDescriptor
public import
    IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.AArch64_GetTranslationStartInfo
public import
  IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.start_translation
public import
  IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.end_translation
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.HaveRME
public import
    IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.AArch64_GenerateDebugExceptions
public import
    IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.AArch64_GenerateDebugExceptionsFrom
public import
    IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.CurrentSecurityState
public import
    IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.HaltOnBreakpointOrWatchpoint
public import
    IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.undefined_SecurityState
public import
  IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.HaltingAllowed
public import
  IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.SetInGuardedPage
public import
    IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.TranslateFrames.AArch64_S1DisabledOutput

/-! Walk-snapshot frames for the AArch64_TranslateAddress leaves (C6-WALK). -/

@[expose] public section