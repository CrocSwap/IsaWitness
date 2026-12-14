/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3SysRegW03B
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.S3SysRegW.SpecialSvcrFp
import IsaWitness.ModelIface.Step.Cycle.Internal.S3SysRegW.SpecialTimersB

/-! # Export `[X]` for `ModelIface.Step.S3SysRegW.Facts03B` (remaining 11/143 Write0..3) -/

namespace IsaWitness.ModelIface.Step.Export.S3SysRegW03B
set_option autoImplicit false

public noncomputable instance [IsaWitness.ModelIface.Step.StepFacts] :
    IsaWitness.ModelIface.Step.S3SysRegW.Facts03B where
  SVCR_SysRegWrite_6af153139ced98f4_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.SVCR_SysRegWrite_6af153139ced98f4_ok
  FPCR_SysRegWrite_b4b7f4f4f63e39e4_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.FPCR_SysRegWrite_b4b7f4f4f63e39e4_ok
  FPSR_SysRegWrite_d0a803d1b7d0c76d_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.FPSR_SysRegWrite_d0a803d1b7d0c76d_ok
  DAIF_SysRegWrite_523f21b562245414_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.DAIF_SysRegWrite_523f21b562245414_ok
  NZCV_SysRegWrite_a24ec14709a57410_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.NZCV_SysRegWrite_a24ec14709a57410_ok
  CNTHPS_CTL_EL2_SysRegWrite_409af44f6007e1b5_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.CNTHPS_CTL_EL2_SysRegWrite_409af44f6007e1b5_ok
  CNTHVS_CTL_EL2_SysRegWrite_e967874807c6082c_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.CNTHVS_CTL_EL2_SysRegWrite_e967874807c6082c_ok
  CNTP_TVAL_EL0_SysRegWrite_eccdee10d8c7f39e_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.CNTP_TVAL_EL0_SysRegWrite_eccdee10d8c7f39e_ok
  CNTHV_CVAL_EL2_SysRegWrite_16bd78456d53d9ab_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.CNTHV_CVAL_EL2_SysRegWrite_16bd78456d53d9ab_ok
  CNTHP_CVAL_EL2_SysRegWrite_ead9355a45d8e73b_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.CNTHP_CVAL_EL2_SysRegWrite_ead9355a45d8e73b_ok
  CNTHV_TVAL_EL2_SysRegWrite_b6bfac5d17f766fc_ok :=
    IsaWitness.ModelIface.Step.S3SysRegW.CNTHV_TVAL_EL2_SysRegWrite_b6bfac5d17f766fc_ok

end IsaWitness.ModelIface.Step.Export.S3SysRegW03B
