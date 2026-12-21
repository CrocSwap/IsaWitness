/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.S3DcVa
public import IsaWitness.ModelIface.Arch.Interface.S3PacWpDet
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.ModelIface.Step.S3DcVa IsaWitness.ModelIface.Arch.S3PacWpDet
namespace IsaWitness.ModelIface.Step.S3Pac
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
variable [IsaWitness.ModelIface.Step.StepFacts]
variable [hWpDet : IsaWitness.ModelIface.Arch.S3PacWpDet.Facts]
def RetP {α : Type} (m : SailM α) (s : IsaWitness.Std.State) (P : α → Prop) : Prop :=
  ∃ v t, m s = .ok v t ∧ t.regs = s.regs ∧ P v

def minTx (r : Regs) (tgx : TGx) (ds : BitVec 1) : Int :=
  if (featureAt r .FEAT_LVA && (tgx == .TGx_64KB)) || (ds == 1#1) then 12 else 16

def maxTx (r : Regs) (tgx : TGx) : Int :=
  if featureAt r .FEAT_TTST then
    match tgx with | .TGx_4KB => 48 | .TGx_16KB => 48 | .TGx_64KB => 47
  else 39

/-- The translation half `Strip` consults: bit 55 of the pointer (as the model computes it). -/
def stripHalf (addr : BitVec 64) : BitVec 1 := BitVec.setWidth 1 (BitVec.join1 [BitVec.access addr
  55])

/-- The configuration premise `Strip ptr` uses: `cfgAt` is defined at the translation half that bit
  55 of `ptr`
selects (under `DataMemoryBacked sX` it is `hB.cfg _`). -/
def StripCfgAt (sX : IsaWitness.Std.State) (ptr : BitVec 64) : Prop :=
  (cfgAt sX (BitVec.replicateBits (stripHalf ptr) 64)).isSome

end IsaWitness.ModelIface.Step.S3Pac
