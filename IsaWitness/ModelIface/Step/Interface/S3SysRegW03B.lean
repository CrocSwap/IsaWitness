/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3SysRegW03A

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Regime IsaWitness.Std.SimdAccess

namespace IsaWitness.ModelIface.Step.S3SysRegW
set_option autoImplicit false

/-- The 12 timer `BitVec 64` bank keys writable by the 6 timer handlers in Write0..3. -/
def w03TimerKeys : List Bank_BitVec_64 := [
  .CNTHPS_CTL_EL2, .CNTHP_CTL_EL2, .CNTP_CTL_EL0,
  .CNTHVS_CTL_EL2, .CNTHV_CTL_EL2, .CNTV_CTL_EL0,
  .CNTHPS_CVAL_EL2, .CNTHP_CVAL_EL2, .CNTP_CVAL_EL0,
  .CNTHVS_CVAL_EL2, .CNTHV_CVAL_EL2, .CNTV_CVAL_EL0
]

/-- Register-delta relation for normal-end EL0 paths of the 11 non-trap Write0..3 handlers. -/
inductive W03RegDelta : Regs → Regs → Prop
  | same (r : Regs) : W03RegDelta r r
  | nzcv (r : Regs) (n z c v : BitVec 1) :
      W03RegDelta r { r with PSTATE := { r.PSTATE with N := n, Z := z, C := c, V := v } }
  | daif (r : Regs) (d a i f : BitVec 1) :
      W03RegDelta r { r with PSTATE := { r.PSTATE with D := d, A := a, I := i, F := f } }
  | fpcr (r : Regs) (v : BitVec 64) : W03RegDelta r (Register.FPCR.set v r)
  | fpsr (r : Regs) (v : BitVec 64) : W03RegDelta r (Register.FPSR.set v r)
  | timer (r : Regs) (k : Bank_BitVec_64) (hk : k ∈ w03TimerKeys) (v : BitVec 64) :
      W03RegDelta r ((Regs.ref_BitVec_64 k).set v r)

/-- Outcome of the 11 remaining Write0..3 EL0 handlers (trap/undef or bounded register update). -/
def SysRegWriteOutcome (s : State)
    (r : EStateM.Result (Sail.Error exception) State Unit) : Prop :=
  (∃ u, r = .error (.User (.Error_Undefined ())) u ∧
    u.regs = s.regs ∧ u.mem = s.mem ∧ u.tags = s.tags) ∨
  (∃ u target ec,
    (target = EL1 ∨ (target = EL2 ∧ SimdAccess.el2At s.regs = true) ∨ target = EL3) ∧
    (ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 29) ∧
    r = AArch64_SystemAccessTrap target ec u ∧
    u.regs = s.regs ∧ u.mem = s.mem ∧ u.tags = s.tags) ∨
  (∃ u, r = .ok () u ∧
    W03RegDelta s.regs u.regs ∧ u.mem = s.mem ∧ u.tags = s.tags)

/-- [F] (D1022/D1031): Step-layer EL0 outcomes for the remaining 11/143 Write0..3 handlers. -/
class Facts03B : Prop where
  SVCR_SysRegWrite_6af153139ced98f4_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s → haveEL s.regs EL3 = true → 0 ≤ t ∧ t ≤ 31 →
      SysRegWriteOutcome s
        (SVCR_SysRegWrite_6af153139ced98f4 el op0 op1 CRn op2 CRm t s)
  FPCR_SysRegWrite_b4b7f4f4f63e39e4_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s → haveEL s.regs EL3 = true → 0 ≤ t ∧ t ≤ 31 →
      SysRegWriteOutcome s
        (FPCR_SysRegWrite_b4b7f4f4f63e39e4 el op0 op1 CRn op2 CRm t s)
  FPSR_SysRegWrite_d0a803d1b7d0c76d_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s → haveEL s.regs EL3 = true → 0 ≤ t ∧ t ≤ 31 →
      SysRegWriteOutcome s
        (FPSR_SysRegWrite_d0a803d1b7d0c76d el op0 op1 CRn op2 CRm t s)
  DAIF_SysRegWrite_523f21b562245414_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s → haveEL s.regs EL3 = true → 0 ≤ t ∧ t ≤ 31 →
      SysRegWriteOutcome s
        (DAIF_SysRegWrite_523f21b562245414 el op0 op1 CRn op2 CRm t s)
  NZCV_SysRegWrite_a24ec14709a57410_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s → haveEL s.regs EL3 = true → 0 ≤ t ∧ t ≤ 31 →
      SysRegWriteOutcome s
        (NZCV_SysRegWrite_a24ec14709a57410 el op0 op1 CRn op2 CRm t s)
  CNTHPS_CTL_EL2_SysRegWrite_409af44f6007e1b5_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s → haveEL s.regs EL3 = true → 0 ≤ t ∧ t ≤ 31 →
      SysRegWriteOutcome s
        (CNTHPS_CTL_EL2_SysRegWrite_409af44f6007e1b5 el op0 op1 CRn op2 CRm t s)
  CNTHVS_CTL_EL2_SysRegWrite_e967874807c6082c_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s → haveEL s.regs EL3 = true → 0 ≤ t ∧ t ≤ 31 →
      SysRegWriteOutcome s
        (CNTHVS_CTL_EL2_SysRegWrite_e967874807c6082c el op0 op1 CRn op2 CRm t s)
  CNTP_TVAL_EL0_SysRegWrite_eccdee10d8c7f39e_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s → haveEL s.regs EL3 = true → 0 ≤ t ∧ t ≤ 31 →
      SysRegWriteOutcome s
        (CNTP_TVAL_EL0_SysRegWrite_eccdee10d8c7f39e el op0 op1 CRn op2 CRm t s)
  CNTHV_CVAL_EL2_SysRegWrite_16bd78456d53d9ab_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s → haveEL s.regs EL3 = true → 0 ≤ t ∧ t ≤ 31 →
      SysRegWriteOutcome s
        (CNTHV_CVAL_EL2_SysRegWrite_16bd78456d53d9ab el op0 op1 CRn op2 CRm t s)
  CNTHP_CVAL_EL2_SysRegWrite_ead9355a45d8e73b_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s → haveEL s.regs EL3 = true → 0 ≤ t ∧ t ≤ 31 →
      SysRegWriteOutcome s
        (CNTHP_CVAL_EL2_SysRegWrite_ead9355a45d8e73b el op0 op1 CRn op2 CRm t s)
  CNTHV_TVAL_EL2_SysRegWrite_b6bfac5d17f766fc_ok :
    ∀ (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
      (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) (s : State),
      SysRegWriteCtx s → haveEL s.regs EL3 = true → 0 ≤ t ∧ t ≤ 31 →
      SysRegWriteOutcome s
        (CNTHV_TVAL_EL2_SysRegWrite_b6bfac5d17f766fc el op0 op1 CRn op2 CRm t s)

end IsaWitness.ModelIface.Step.S3SysRegW
