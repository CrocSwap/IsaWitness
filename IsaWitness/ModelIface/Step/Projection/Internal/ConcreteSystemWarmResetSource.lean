/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteTactics
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open IsaWitness.Std.UserView.ConcreteSystemWrite IsaWitness.Std.UserView.ConcreteSystemAgreement
    IsaWitness.Std.Kit.Closure

namespace IsaWitness.Std.UserView.ConcreteSystemWrite
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register ArmFull.Feature
open IsaWitness.Std IsaWitness.Std.Kit.Closure
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option maxRecDepth 24000
set_option autoImplicit false
public section

def warmResetStartup (tail : SailM Unit) : SailM Unit := do
  let w__4 ← (( do
    if ((← do
         let w__0 ← (( do (HighestEL ()) ) : SailM (BitVec 2) )
         (pure (((w__0 == EL1) : Bool)))) : Bool)
    then (pure true)
    else
      (do
        if ((← do
             let w__1 ← (( do (HighestEL ()) ) : SailM (BitVec 2) )
             (pure (((w__1 == EL2) : Bool)))) : Bool)
        then (pure true)
        else
          (do
            let w__2 ← (( do (HighestEL ()) ) : SailM (BitVec 2) )
            (pure (((w__2 == EL3) : Bool))))) ) : SailM Bool )
  ArmFull.assert w__4 "sail-inputs/13-reset.sail:1400.71-1400.72"
  writeReg FEAT_DoubleLock_IMPLEMENTED false
  writeReg FEAT_EPAC_IMPLEMENTED false
  (InitVariantImplemented ())
  (InitFeatureImpl ())
  tail

theorem warmResetStartup_eq (tail : SailM Unit) : warmResetStartup tail = (do
  let w__4 ← (( do
    if ((← do
         let w__0 ← (( do (HighestEL ()) ) : SailM (BitVec 2) )
         (pure (((w__0 == EL1) : Bool)))) : Bool)
    then (pure true)
    else
      (do
        if ((← do
             let w__1 ← (( do (HighestEL ()) ) : SailM (BitVec 2) )
             (pure (((w__1 == EL2) : Bool)))) : Bool)
        then (pure true)
        else
          (do
            let w__2 ← (( do (HighestEL ()) ) : SailM (BitVec 2) )
            (pure (((w__2 == EL3) : Bool))))) ) : SailM Bool )
  ArmFull.assert w__4 "sail-inputs/13-reset.sail:1400.71-1400.72"
  writeReg FEAT_DoubleLock_IMPLEMENTED false
  writeReg FEAT_EPAC_IMPLEMENTED false
  (InitVariantImplemented ())
  (InitFeatureImpl ())
  tail
  ) := by rfl

def warmResetCold (cold : Bool) : SailM Unit := do
  if (cold : Bool)
  then
    (do
      let w__5 ← (( do readReg ID_AA64PFR0_EL1 ) : SailM (BitVec 64) )
      writeReg ID_AA64PFR0_EL1 (Sail.BitVec.updateSubrange w__5 15 12 CFG_ID_AA64PFR0_EL1_EL3)
      let w__6 ← (( do readReg ID_AA64PFR0_EL1 ) : SailM (BitVec 64) )
      writeReg ID_AA64PFR0_EL1 (Sail.BitVec.updateSubrange w__6 11 8 CFG_ID_AA64PFR0_EL1_EL2)
      let w__7 ← (( do readReg ID_AA64PFR0_EL1 ) : SailM (BitVec 64) )
      writeReg ID_AA64PFR0_EL1 (Sail.BitVec.updateSubrange w__7 7 4 CFG_ID_AA64PFR0_EL1_EL1)
      let w__8 ← (( do readReg ID_AA64PFR0_EL1 ) : SailM (BitVec 64) )
      writeReg ID_AA64PFR0_EL1 (Sail.BitVec.updateSubrange w__8 3 0 CFG_ID_AA64PFR0_EL1_EL0)
      let w__9 ← (( do readReg OSLSR_EL1 ) : SailM (BitVec 64) )
      writeReg OSLSR_EL1 (Sail.BitVec.updateSubrange w__9 1 1 1#1)
      let w__10 ← (( do readReg RMR_EL3 ) : SailM (BitVec 64) )
      let w__11 ← (( do readReg CFG_RMR_AA64 ) : SailM (BitVec 1) )
      writeReg RMR_EL3 (Sail.BitVec.updateSubrange w__10 0 0 w__11))
  else (pure (()))

def warmResetVariant (tail : SailM Unit) : SailM Unit := do
  let w__12 ← (( do readReg RMR_EL3 ) : SailM (BitVec 64) )
  if (((_get_RMR_EL3_Type_AA64 w__12) == 1#1) : Bool)
  then
    (do
      writeReg __highest_el_aarch32 false
      let w__13 ← (( do readReg CFG_RVBAR ) : SailM (BitVec 64) )
      (SetResetVector w__13)
      (AArch64_TakeReset false))
  else
    (do
      let questionMark ← (( do (HighestEL ()) ) : SailM (BitVec 2) )
      if ((questionMark == EL3) : Bool)
      then
        (do
          let w__14 ← (( do readReg ID_AA64PFR0_EL1 ) : SailM (BitVec 64) )
          ArmFull.assert ((_get_ID_AA64PFR0_EL1_Type_EL3 w__14) == 0b0010#4)
              "sail-inputs/13-reset.sail:1420.51-1420.52")
      else
        (do
          if ((questionMark == EL2) : Bool)
          then
            (do
              let w__15 ← (( do readReg ID_AA64PFR0_EL1 ) : SailM (BitVec 64) )
              ArmFull.assert ((_get_ID_AA64PFR0_EL1_Type_EL2 w__15) == 0b0010#4)
                  "sail-inputs/13-reset.sail:1423.51-1423.52")
          else
            (do
              if ((questionMark == EL1) : Bool)
              then
                (do
                  let w__16 ← (( do readReg ID_AA64PFR0_EL1 ) : SailM (BitVec 64) )
                  ArmFull.assert ((_get_ID_AA64PFR0_EL1_Type_EL1 w__16) == 0b0010#4)
                      "sail-inputs/13-reset.sail:1426.51-1426.52")
              else (pure (()))))
      writeReg __highest_el_aarch32 true
      let w__17 ← (( do readReg FeatureImpl ) : SailM (Vector Bool 259) )
      writeReg FeatureImpl (vectorUpdate w__17
        (Sail.Int.toNatChecked ((num_of_Feature FEAT_AA64EL0))) false)
      let w__18 ← (( do readReg FeatureImpl ) : SailM (Vector Bool 259) )
      writeReg FeatureImpl (vectorUpdate w__18
        (Sail.Int.toNatChecked ((num_of_Feature FEAT_AA64EL1))) false)
      let w__19 ← (( do readReg FeatureImpl ) : SailM (Vector Bool 259) )
      writeReg FeatureImpl (vectorUpdate w__19
        (Sail.Int.toNatChecked ((num_of_Feature FEAT_AA64EL2))) false)
      let w__20 ← (( do readReg FeatureImpl ) : SailM (Vector Bool 259) )
      writeReg FeatureImpl (vectorUpdate w__20
        (Sail.Int.toNatChecked ((num_of_Feature FEAT_AA64EL3))) false)
      let w__21 ← (( do readReg __ignore_rvbar_in_aarch32 ) : SailM Bool )
      if (w__21 : Bool)
      then
        (do
          (SetResetVector (Sail.BitVec.zeroExtend 0x0#4 64)))
      else
        (do
          let w__22 ← (( do readReg CFG_RVBAR ) : SailM (BitVec 64) )
          (SetResetVector w__22))
      let w__23 ← (( do (HaveEL EL3) ) : SailM Bool )
      if (w__23 : Bool)
      then
        (do
          let w__24 ← (( do readReg SCR ) : SailM (BitVec 32) )
          writeReg SCR (Sail.BitVec.updateSubrange w__24 0 0 0#1))
      else (pure (()))
      (AArch32_TakeReset false))
  tail

theorem warmResetVariant_eq (tail : SailM Unit) : warmResetVariant tail = (do
  let w__12 ← (( do readReg RMR_EL3 ) : SailM (BitVec 64) )
  if (((_get_RMR_EL3_Type_AA64 w__12) == 1#1) : Bool)
  then
    (do
      writeReg __highest_el_aarch32 false
      let w__13 ← (( do readReg CFG_RVBAR ) : SailM (BitVec 64) )
      (SetResetVector w__13)
      (AArch64_TakeReset false))
  else
    (do
      let questionMark ← (( do (HighestEL ()) ) : SailM (BitVec 2) )
      if ((questionMark == EL3) : Bool)
      then
        (do
          let w__14 ← (( do readReg ID_AA64PFR0_EL1 ) : SailM (BitVec 64) )
          ArmFull.assert ((_get_ID_AA64PFR0_EL1_Type_EL3 w__14) == 0b0010#4)
              "sail-inputs/13-reset.sail:1420.51-1420.52")
      else
        (do
          if ((questionMark == EL2) : Bool)
          then
            (do
              let w__15 ← (( do readReg ID_AA64PFR0_EL1 ) : SailM (BitVec 64) )
              ArmFull.assert ((_get_ID_AA64PFR0_EL1_Type_EL2 w__15) == 0b0010#4)
                  "sail-inputs/13-reset.sail:1423.51-1423.52")
          else
            (do
              if ((questionMark == EL1) : Bool)
              then
                (do
                  let w__16 ← (( do readReg ID_AA64PFR0_EL1 ) : SailM (BitVec 64) )
                  ArmFull.assert ((_get_ID_AA64PFR0_EL1_Type_EL1 w__16) == 0b0010#4)
                      "sail-inputs/13-reset.sail:1426.51-1426.52")
              else (pure (()))))
      writeReg __highest_el_aarch32 true
      let w__17 ← (( do readReg FeatureImpl ) : SailM (Vector Bool 259) )
      writeReg FeatureImpl (vectorUpdate w__17
        (Sail.Int.toNatChecked ((num_of_Feature FEAT_AA64EL0))) false)
      let w__18 ← (( do readReg FeatureImpl ) : SailM (Vector Bool 259) )
      writeReg FeatureImpl (vectorUpdate w__18
        (Sail.Int.toNatChecked ((num_of_Feature FEAT_AA64EL1))) false)
      let w__19 ← (( do readReg FeatureImpl ) : SailM (Vector Bool 259) )
      writeReg FeatureImpl (vectorUpdate w__19
        (Sail.Int.toNatChecked ((num_of_Feature FEAT_AA64EL2))) false)
      let w__20 ← (( do readReg FeatureImpl ) : SailM (Vector Bool 259) )
      writeReg FeatureImpl (vectorUpdate w__20
        (Sail.Int.toNatChecked ((num_of_Feature FEAT_AA64EL3))) false)
      let w__21 ← (( do readReg __ignore_rvbar_in_aarch32 ) : SailM Bool )
      if (w__21 : Bool)
      then
        (do
          (SetResetVector (Sail.BitVec.zeroExtend 0x0#4 64)))
      else
        (do
          let w__22 ← (( do readReg CFG_RVBAR ) : SailM (BitVec 64) )
          (SetResetVector w__22))
      let w__23 ← (( do (HaveEL EL3) ) : SailM Bool )
      if (w__23 : Bool)
      then
        (do
          let w__24 ← (( do readReg SCR ) : SailM (BitVec 32) )
          writeReg SCR (Sail.BitVec.updateSubrange w__24 0 0 0#1))
      else (pure (()))
      (AArch32_TakeReset false))
  tail
  ) := by rfl

def warmResetConfig  : SailM Unit := do
  let w__25 ← (( do readReg ZCR_EL3_LEN_VALUE ) : SailM Int )
  if ((w__25 != (Neg.neg 1)) : Bool)
  then
    (do
      let w__26 ← (( do readReg ZCR_EL3 ) : SailM (BitVec 64) )
      let w__27 ← (( do readReg ZCR_EL3_LEN_VALUE ) : SailM Int )
      writeReg ZCR_EL3 (Sail.BitVec.updateSubrange w__26 3 0 (integer_subrange w__27 3 0)))
  else (pure (()))
  let w__28 ← (( do readReg CPTR_EL3_EZ_VALUE ) : SailM Int )
  if ((w__28 != (Neg.neg 1)) : Bool)
  then
    (do
      let w__29 ← (( do readReg CPTR_EL3 ) : SailM (BitVec 64) )
      let w__30 ← (( do readReg CPTR_EL3_EZ_VALUE ) : SailM Int )
      writeReg CPTR_EL3 (Sail.BitVec.updateSubrange w__29 8 8
        (BitVec.setWidth 1 (BitVec.join1 [(integer_access w__30 0)]))))
  else (pure (()))
  let w__31 ← (( do readReg CPTR_EL3_ESM_VALUE ) : SailM Int )
  if ((w__31 != (Neg.neg 1)) : Bool)
  then
    (do
      let w__32 ← (( do readReg CPTR_EL3 ) : SailM (BitVec 64) )
      let w__33 ← (( do readReg CPTR_EL3_ESM_VALUE ) : SailM Int )
      writeReg CPTR_EL3 (Sail.BitVec.updateSubrange w__32 12 12
        (BitVec.setWidth 1 (BitVec.join1 [(integer_access w__33 0)]))))
  else (pure (()))
  let w__34 ← (( do readReg SMCR_EL3_LEN_VALUE ) : SailM Int )
  if ((w__34 != (Neg.neg 1)) : Bool)
  then
    (do
      let w__35 ← (( do readReg SMCR_EL3 ) : SailM (BitVec 64) )
      let w__36 ← (( do readReg SMCR_EL3_LEN_VALUE ) : SailM Int )
      writeReg SMCR_EL3 (Sail.BitVec.updateSubrange w__35 3 0 (integer_subrange w__36 3 0)))
  else (pure (()))

theorem warmResetConfig_eq  : warmResetConfig = (do
  let w__25 ← (( do readReg ZCR_EL3_LEN_VALUE ) : SailM Int )
  if ((w__25 != (Neg.neg 1)) : Bool)
  then
    (do
      let w__26 ← (( do readReg ZCR_EL3 ) : SailM (BitVec 64) )
      let w__27 ← (( do readReg ZCR_EL3_LEN_VALUE ) : SailM Int )
      writeReg ZCR_EL3 (Sail.BitVec.updateSubrange w__26 3 0 (integer_subrange w__27 3 0)))
  else (pure (()))
  let w__28 ← (( do readReg CPTR_EL3_EZ_VALUE ) : SailM Int )
  if ((w__28 != (Neg.neg 1)) : Bool)
  then
    (do
      let w__29 ← (( do readReg CPTR_EL3 ) : SailM (BitVec 64) )
      let w__30 ← (( do readReg CPTR_EL3_EZ_VALUE ) : SailM Int )
      writeReg CPTR_EL3 (Sail.BitVec.updateSubrange w__29 8 8
        (BitVec.setWidth 1 (BitVec.join1 [(integer_access w__30 0)]))))
  else (pure (()))
  let w__31 ← (( do readReg CPTR_EL3_ESM_VALUE ) : SailM Int )
  if ((w__31 != (Neg.neg 1)) : Bool)
  then
    (do
      let w__32 ← (( do readReg CPTR_EL3 ) : SailM (BitVec 64) )
      let w__33 ← (( do readReg CPTR_EL3_ESM_VALUE ) : SailM Int )
      writeReg CPTR_EL3 (Sail.BitVec.updateSubrange w__32 12 12
        (BitVec.setWidth 1 (BitVec.join1 [(integer_access w__33 0)]))))
  else (pure (()))
  let w__34 ← (( do readReg SMCR_EL3_LEN_VALUE ) : SailM Int )
  if ((w__34 != (Neg.neg 1)) : Bool)
  then
    (do
      let w__35 ← (( do readReg SMCR_EL3 ) : SailM (BitVec 64) )
      let w__36 ← (( do readReg SMCR_EL3_LEN_VALUE ) : SailM Int )
      writeReg SMCR_EL3 (Sail.BitVec.updateSubrange w__35 3 0 (integer_subrange w__36 3 0)))
  else (pure (()))
  ) := by rfl

theorem warmResetSource :
    TakeReset false = warmResetStartup (do warmResetCold false; warmResetVariant warmResetConfig) :=
        by
  unfold TakeReset warmResetStartup warmResetCold warmResetVariant warmResetConfig
  rfl

theorem warmResetCold_inactive : warmResetCold false = (pure () : SailM Unit) := by
  unfold warmResetCold
  rfl


end
end IsaWitness.Std.UserView.ConcreteSystemWrite
