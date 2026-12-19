/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.Arch.Interface.Exception.EntryLiveness

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Step.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

/-- Exception-entry premises for a faulting EL0 data load
(matching `S3DataAbort.dataAbort_take_log`). -/
structure DataAbortReady (s : State) : Prop where
  phase : IsaWitness.Std.UserView.CycleExecReady s
  lcfg : IsaWitness.Std.Exception.EntryLivenessConfig s.regs
  noTme : featureAt s.regs .FEAT_TME = false
  noNv2 : featureAt s.regs .FEAT_NV2 = false
  notT16 : s.regs.«__ThisInstrEnc» ≠ .__T16

end IsaWitness.ModelIface.Step.TwoRun
