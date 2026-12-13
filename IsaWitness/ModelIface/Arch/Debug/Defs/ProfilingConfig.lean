module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Debug.Defs.OffStmt

/-! Definitions of `IsaWitness.Std.Arch.Debug.Internal.ProfilingConfig` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Debug.Internal.ProfilingConfig`). -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime
open IsaWitness.Std.BtiStep (bumpsState bumpsState_regs)
open IsaWitness.Std.Exception.Drive (Same Keeps)

namespace IsaWitness.Std.Debug
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section

omit hMF in
/-- AArch64 EL0 running in the Non-secure security state on a VHE host with EL3
present and no Realm state. -/
structure HostProfilingContext (r : Regs) : Prop where
  el0 : r.PSTATE.EL = EL0
  aarch64 : r.PSTATE.nRW = 0#1
  aa64el0 : featureAt r .FEAT_AA64EL0 = true
  noAArch32Above : noAArch32Above r
  noRme : featureAt r .FEAT_RME = false
  el3 : haveEL r EL3 = true
  el2 : haveEL r EL2 = true
  ns : _get_SCR_EL3_Type_NS (r.bank_BitVec_64 .SCR_EL3) = 1#1
  tge : _get_HCR_EL2_Type_TGE (r.bank_BitVec_64 .HCR_EL2) = 1#1

end
end IsaWitness.Std.Debug
