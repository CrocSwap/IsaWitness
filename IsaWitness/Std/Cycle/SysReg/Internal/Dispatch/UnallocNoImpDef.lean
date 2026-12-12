module
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Defs
public import IsaWitness.Std.Cycle.Proof.S3SysUnalloc
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe

/-! # DISPRES-90 W9 / D318: the dispatcher's unallocated fallback, outside the IMPDEF space

`UnallocOK` (Dispatch/Defs) quantifies over every encoding, but `AArch64_UnallocatedSysRegAccess` ends in
`Error_ImplementationDefined` for `op0 ∈ {01, 11}`, `CRn ∈ {1011, 1111}` (the IMPLEMENTATION DEFINED system-register
space), which `AllowedExc` rejects. So `UnallocOK` is false at EL0. `UnallocOKNoImpDef` adds the premise
`NotImpDefEnc op0 crn`, and `unallocOKNoImpDef` proves it from `WriteFpOK` and `nRW = 0` alone, by the EL0 case
analysis `unallocAny_ps` (S3SysUnalloc). The dispatcher variant discharges `NotImpDefEnc` from the word premise
`noImpDefSys`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

@[expose] public section

/-- The encoding is outside the IMPLEMENTATION DEFINED system-register space (`op0 ∈ {01, 11}` with
`CRn ∈ {1011, 1111}`). -/
def NotImpDefEnc (op0 : BitVec 2) (crn : BitVec 4) : Prop :=
  ((op0 == 0b01#2 || op0 == 0b11#2) && (crn == 0b1011#4 || crn == 0b1111#4)) = false

instance (op0 : BitVec 2) (crn : BitVec 4) : Decidable (NotImpDefEnc op0 crn) :=
  inferInstanceAs (Decidable (_ = false))

/-- The dispatcher's last-segment fallback is terminal-safe outside the IMPDEF space. -/
abbrev UnallocOKNoImpDef (W : Footprint) (sX : State) : Prop :=
  ∀ op0 op1 crn op2 crm read t, 0 ≤ t ∧ t ≤ 31 → NotImpDefEnc op0 crn →
    GT W sX (AArch64_UnallocatedSysRegAccess op0 op1 crn op2 crm read t)

end

public section

variable {W : Footprint} {sX : State}

/-- **`UnallocOKNoImpDef`, unconditionally** (beyond the dispatcher's own `WriteFpOK` and AArch64 premises). -/
theorem unallocOKNoImpDef (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) : UnallocOKNoImpDef W sX :=
  fun op0 op1 crn op2 crm read t _ himp =>
    g_of_pt (pt_of_ps (SysOpsW.unallocAny_ps hW ha64 op0 op1 crn op2 crm read t himp))

/-- From the dispatch context. -/
theorem unallocOKNoImpDef_of_ctx (ctx : SysRegCtx W sX) : UnallocOKNoImpDef W sX :=
  unallocOKNoImpDef ctx.fp ctx.a64

/-- Non-vacuity: an ordinary encoding (op0 11, CRn 0000) is outside the IMPDEF space. -/
theorem notImpDefEnc_id : NotImpDefEnc 0b11#2 0b0000#4 := by decide

/-- Negative control: op0 11, CRn 1011 is IMPDEF space, so the premise excludes it. -/
theorem not_notImpDefEnc_impdef : ¬ NotImpDefEnc 0b11#2 0b1011#4 := by decide

end

end IsaWitness.Std.Cycle.Proof.SysGen
