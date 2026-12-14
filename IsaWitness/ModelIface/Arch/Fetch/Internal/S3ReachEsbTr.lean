/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S3ReachEsbB
import IsaWitness.ModelIface.Arch.Fetch.Internal.S3ReachBothTr

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std

namespace IsaWitness.ModelIface.Arch.S3ReachEsb
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000

theorem translate_esb (va : BitVec 64) (acc : AccessDescriptor) (a : Bool) (n : Int) :
    Kit.Core.SuccessFrame.Preserves esbProj2 (AArch64_TranslateAddress va acc a n) := by
  intro s v t ok
  exact congrArg Prod.snd (S3ReachBoth.translate va acc a n s v t ok)

end IsaWitness.ModelIface.Arch.S3ReachEsb
