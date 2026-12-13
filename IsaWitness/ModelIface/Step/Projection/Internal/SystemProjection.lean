/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.UserView.Liftable
public import IsaWitness.ModelIface.Step.Interface.Ready

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
@[expose] public section

namespace IsaWitness.Std.UserView

/-- Agreement for forms with separately interpreted debug, transactional, timed-wait and pair-system effects. -/
def systemEffectsProfile : LiftProfile :=
  { systemProfile with
    config := systemProfile.config ++
      [.bBool .__isb_is_branch, .bBitVec_64 .HCRX_EL2, .bBitVec_64 .OSDLR_EL1, .bBitVec_64 .DBGPRCR_EL1,
       .bSignal .DBGEN, .bSignal .SPIDEN, .bSignal .RLPIDEN]
    calls := systemProfile.calls ++ [.debug, .failDsbTransaction, .timedWait, .sysInstr128] }

end IsaWitness.Std.UserView
