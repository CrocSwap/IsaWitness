/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import ArmFull
public import IsaWitness.ModelIface.Core.Interface.Laws

public section

/-! [F] Frame facts that Step cites (D664, D676)

For each listed model function, one of:
- `frame_F`: every run (any result) leaves the listed register locations unchanged. These are
  exactly the locations a Step projection reads.
- `regs_F`: every run leaves every register location unchanged. Turning this into
  `regs = s.regs` takes location completeness, which is Core's lemma, not stated here.
- `frameMem_F`: every run leaves memory and tags unchanged.

Stated over Core vocabulary only (`Agree`, `resultState`, `St`). `Summary.Export` proves them
from the frame summaries, the frame G facts `okL.F`. The list comes from the Step frame users
(prof-P4a/frameusers-locs.tsv, l6-2): the register-only projections whose locations
`sig.F` does not write. -/

namespace IsaWitness.ModelIface.Summary

open IsaWitness.Std

/-- The frame facts, for the model laws `L` they are proved under. -/
class FrameFacts (L : FLaws) : Prop where
  frame_PMUEvent : ∀ (pmuevent : BitVec 16) (s : St),
    Agree [.field .Branchtypetaken, .bBitVec_32 ._EDSCR, .bBitVec_64 .BRBFCR_EL1,
      .bBitVec_64 .BRBTS_EL1] s.regs (resultState (ArmFull.Functions.PMUEvent pmuevent s)).regs
  frame_SSAdvance : ∀ (u : Unit) (s : St),
    Agree [.field .Branchtypetaken] s.regs (resultState (ArmFull.Functions.SSAdvance u s)).regs
  frame_SPEPreExecution : ∀ (u : Unit) (s : St),
    Agree [.field .«__ThisInstrEnc», .bBitVec_32 .«__ThisInstr», .bBitVec_32 ._EDSCR,
      .bBitVec_64 .BRBFCR_EL1, .bBitVec_64 .BRBTS_EL1] s.regs
      (resultState (ArmFull.Functions.SPEPreExecution u s)).regs
  frame_NoFault__1 : ∀ (accdesc : ArmFull.AccessDescriptor) (s : St),
    Agree [.pstate .nRW, .bBitVec_32 ._EDSCR, .bBitVec_64 .MDCCSR_EL0, .bBitVec_64 .OSECCR_EL1,
      .field .FeatureImpl, .field .TSTATE, .bBitVec_64 .MDSCR_EL1, .bBool .SPESampleInFlight]
      s.regs (resultState (ArmFull.Functions.NoFault__1 accdesc s)).regs
  frame_GranuleProtectionCheck :
    ∀ (addrdesc : ArmFull.AddressDescriptor) (accdesc : ArmFull.AccessDescriptor) (s : St),
    Agree [.pstate .nRW, .bBitVec_32 ._EDSCR, .bBitVec_64 .MDCCSR_EL0, .bBitVec_64 .OSECCR_EL1,
      .field .FeatureImpl, .field .TSTATE, .bBitVec_64 .MDSCR_EL1, .bBool .SPESampleInFlight]
      s.regs (resultState (ArmFull.Functions.GranuleProtectionCheck addrdesc accdesc s)).regs
  frame_AArch64_TranslateAddress :
    ∀ (va : BitVec 64) (accdesc : ArmFull.AccessDescriptor) (aligned : Bool) (size : Int)
      (s : St),
    Agree [.field .FeatureImpl] s.regs
      (resultState (ArmFull.Functions.AArch64_TranslateAddress va accdesc aligned size s)).regs
  regs_AArch64_GenerateDebugExceptions : ∀ (u : Unit) (s : St) (l : Loc),
    Agree [l] s.regs (resultState (ArmFull.Functions.AArch64_GenerateDebugExceptions u s)).regs
  regs_HaltingAllowed : ∀ (u : Unit) (s : St) (l : Loc),
    Agree [l] s.regs (resultState (ArmFull.Functions.HaltingAllowed u s)).regs
  regs_TranslationRegime : ∀ (el : BitVec 2) (s : St) (l : Loc),
    Agree [l] s.regs (resultState (ArmFull.Functions.TranslationRegime el s)).regs
  regs_AArch64_GetTranslationStartInfo :
    ∀ (regime : ArmFull.Regime) (ss : ArmFull.SecurityState) (accdesc : ArmFull.AccessDescriptor)
      (va : BitVec 64) (size : Int) (s : St) (l : Loc),
    Agree [l] s.regs (resultState
      (ArmFull.Functions.AArch64_GetTranslationStartInfo regime ss accdesc va size s)).regs
  regs_AArch64_RestrictPrediction :
    ∀ (val_name : BitVec 64) (restriction : ArmFull.RestrictType) (s : St) (l : Loc),
    Agree [l] s.regs
      (resultState (ArmFull.Functions.AArch64_RestrictPrediction val_name restriction s)).regs
  regs_DebugTarget : ∀ (u : Unit) (s : St) (l : Loc),
    Agree [l] s.regs (resultState (ArmFull.Functions.DebugTarget u s)).regs
  frameMem_AArch64_CheckDebug :
    ∀ (vaddress : BitVec 64) (accdesc : ArmFull.AccessDescriptor) (size : Int) (s : St),
    (resultState (ArmFull.Functions.AArch64_CheckDebug vaddress accdesc size s)).mem = s.mem ∧
      (resultState (ArmFull.Functions.AArch64_CheckDebug vaddress accdesc size s)).tags = s.tags

end IsaWitness.ModelIface.Summary
