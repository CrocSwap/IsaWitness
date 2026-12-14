/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Translate.Internal.S3StraddleTac

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std.Translate
    IsaWitness.Std.Translate.Proof IsaWitness.Std.ArchFacts

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

namespace IsaWitness.Std.ArchFacts.S3Straddle
set_option autoImplicit false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem el20_e0pd_upper (s0 : State) (b : Bool) (hE : EvalTo (HaveE0PDExt ()) s0 b) :
    OkR (AArch64_S1TTWParamsEL20 .SS_NonSecure .VARange_UPPER) s0
      (fun a => a.e0pd =
        (if b then _get_TCR_EL2_Type_E0PD1 (Register.TCR_EL2.get s0.regs) else 0#1)) := by
  unfold AArch64_S1TTWParamsEL20
  e0pd_tac

end IsaWitness.Std.ArchFacts.S3Straddle
