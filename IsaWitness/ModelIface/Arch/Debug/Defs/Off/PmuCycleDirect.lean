module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.PmuCycle

/-! Definitions of `IsaWitness.Std.Arch.Debug.Internal.Off.PmuCycleDirect` (charter H6:
  definition-only module; the proofs stay in
  `IsaWitness.Std.Arch.Debug.Internal.Off.PmuCycleDirect`). -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.StepRuntime

namespace IsaWitness.Std.Debug.Off

set_option autoImplicit false
set_option maxRecDepth 100000

omit hMF in
/-- The cycle-counter increment either bypasses the legacy divide-by-64 clock
or uses the AArch64 long-cycle counter setting. -/
def PmuCycleDirect (r : Regs) : Prop :=
  featureAt r .FEAT_AA32EL0 = false ∨ _get_PMCR_EL0_Type_LC (Register.PMCR_EL0.get r) = 1#1

omit hMF in
/-- The exact register locations the direct cycle-counter increment can write. -/
inductive CycleCounterRegs (r : Regs) : Regs → Prop where
  | same : CycleCounterRegs r r
  | counter (value : BitVec 64) : CycleCounterRegs r (Register.PMCCNTR_EL0.set value r)
  | overflow (count flagsSet flagsClear : BitVec 64) : CycleCounterRegs r
      (Register.PMOVSCLR_EL0.set flagsClear
        (Register.PMOVSSET_EL0.set flagsSet (Register.PMCCNTR_EL0.set count r)))

-- CORE: combine the cycle-counter query with the generated transfer, keeping the precise register
-- cases.
end IsaWitness.Std.Debug.Off
