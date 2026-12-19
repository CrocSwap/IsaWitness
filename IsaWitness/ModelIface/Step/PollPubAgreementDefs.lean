/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.SpeQueryAgreementDefs

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
namespace IsaWitness.Std.UserView.PollPub
set_option autoImplicit false

/-- The poll's control reads that may steer a choice draw. -/
def pollPubReads : List Loc :=
  SpeQuery.speReads ++
    [.bBitVec_64 .SCTLR_EL1, .bBitVec_64 .SCTLR_EL2, .bBitVec_64 .SCTLR_EL3,
     .bBitVec_64 .HCRX_EL2, .bBitVec_32 ._HCR]

def PollActionAgreement {α : Type} (p : SailM α) : Prop := ActionRequires pollPubReads p

end IsaWitness.Std.UserView.PollPub
