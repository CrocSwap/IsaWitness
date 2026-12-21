/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Shims
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.Receipts

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.S3DcVa.Receipts
set_option autoImplicit false

theorem catchQuiet_of_off :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {s t : IsaWitness.Std.State},
      IsaWitness.Std.Debug.Off s → Eq.{1} t.regs s.regs → IsaWitness.Std.Exception.CatchQuiet t :=
  @_root_.IsaWitness.ModelIface.Step.S3DcVa.catchQuiet_of_off

theorem entryCtx_of_regs :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {s before : IsaWitness.Std.State},
      IsaWitness.Std.Debug.UserCtx s →
        IsaWitness.Std.Debug.Off s →
          Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_RME) Bool.false →
            Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_TME) Bool.false →
              Eq.{1} before.regs s.regs →
                ∀ (target : BitVec (2 : Nat)),
                  Or (Eq.{1} target (BitVec.ofNat (2 : Nat) (1 : Nat)))
                      (And (Eq.{1} target (BitVec.ofNat (2 : Nat) (2 : Nat)))
                        (Eq.{1} (IsaWitness.Std.SimdAccess.el2At s.regs) Bool.true)) →
                    IsaWitness.Std.Exception.Iesb.EntryCtx target before :=
  @_root_.IsaWitness.ModelIface.Step.S3DcVa.entryCtx_of_regs

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.S3DcVa.Receipts
