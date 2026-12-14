/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.Base.Interface.FormSchema

@[expose] public noncomputable section

namespace IsaWitness.ModelIface.Arch.S3ProfileOff
set_option autoImplicit false
open IsaWitness.Std IsaWitness.Std.Debug

/-- Read-only debug registers tracked by `CycleExecuteFrames.readinessDebug`. -/
def readinessDebug (s : State) : BitVec 32 × BitVec 64 × BitVec 64 :=
  (s.regs.bank_BitVec_32 ._EDSCR,
   s.regs.bank_BitVec_64 .BRBFCR_EL1,
   s.regs.bank_BitVec_64 .BRBTS_EL1)

/-- [F] (D1026): Profiling calls are quiet under `Debug.Off` + `UserCtx` and preserve
`readinessDebug`. -/
class Facts : Prop where
  profileOff : ∀ (s : State) (op : ProfOp), Off s → UserCtx s → Quiet (Call.profile op).run s ()
  call_profile_readinessDebug_of_off : ∀ {u t : State}, Off u → ∀ (op : ProfOp),
    (Call.profile op).run u = .ok () t → readinessDebug t = readinessDebug u

end IsaWitness.ModelIface.Arch.S3ProfileOff
