module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.MpamIFetch
public import IsaWitness.ModelIface.Core.Interface.Roots

/-! Definitions of `IsaWitness.Std.Arch.Memory.Internal.MpamIFetch` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Memory.Internal.MpamIFetch`). -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.Regime IsaWitness.Std.SimdAccess

namespace IsaWitness.Std.Mem
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false











variable (r : Regs) (h32 : noAArch32Above r) (h64 : featureAt r .FEAT_AA64EL0 = true)



end IsaWitness.Std.Mem
end
