module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.Seg5
public import IsaWitness.ModelIface.Arch.Exception.Feat
public import IsaWitness.ModelIface.Arch.Exception.Internal.PreEq
public import IsaWitness.ModelIface.Arch.Exception.Defs.Tail

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.Head5` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.Head5`). -/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

/-- The tail of `head5`: target EL, AArch64, SP_ELx, then SPSR and ELR of the new level. -/
noncomputable def tail5 (el : BitVec 2) (ret spsr : BitVec 64) : SailM Unit := do
  let w__65 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  writeReg Register.PSTATE { w__65 with EL := el }
  let w__66 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  writeReg Register.PSTATE { w__66 with nRW := 0#1 }
  let w__67 ← (( do readReg Register.PSTATE ) : SailM ProcState )
  writeReg Register.PSTATE { w__67 with SP := 1#1 }
  (SPSR_set (N := 64) spsr)
  (ELR_set__1 ret)

/-- The GCS exception-lock prefix of `head5`. -/
noncomputable def gcs5 (target_el : BitVec 2) : SailM Unit := do
  let w__59 ← (( do (HaveGCS ()) ) : SailM Bool )
  if (w__59 : Bool)
  then
    (do
      let w__60 ← (( do readReg Register.PSTATE ) : SailM ProcState )
      if ((w__60.EL == target_el) : Bool)
      then
        (do
          let w__61 ← (( do (GetCurrentEXLOCKEN ()) ) : SailM Bool )
          if (w__61 : Bool)
          then
            (do
              let w__62 ← (( do readReg Register.PSTATE ) : SailM ProcState )
              writeReg Register.PSTATE { w__62 with EXLOCK := 1#1 })
          else
            (do
              let w__63 ← (( do readReg Register.PSTATE ) : SailM ProcState )
              writeReg Register.PSTATE { w__63 with EXLOCK := 0#1 }))
      else
        (do
          let w__64 ← (( do readReg Register.PSTATE ) : SailM ProcState )
          writeReg Register.PSTATE { w__64 with EXLOCK := 0#1 }))
  else (pure (()))

end IsaWitness.Std.Exception
