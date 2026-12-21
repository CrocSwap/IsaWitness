/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0009
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Interface.S3Straddle
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TypedMemDefs
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedMemBounds

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.TypedMemBounds
set_option autoImplicit false

theorem of_quantity :
    ∀ [inst : IsaWitness.ModelIface.Step.StepFacts]
      [st : IsaWitness.ModelIface.Arch.S3Straddle.Facts] {va : BitVec (64 : Nat)} {n : Nat}
      {acc : ArmFull.AccessDescriptor} {wr : Bool},
      Eq.{1} acc.el ArmFull.Functions.EL0 →
        IsaWitness.Std.Leak.Rel2.isReleaseAccType acc →
          Eq.{1} (ite.{1} (Eq.{1} wr Bool.true) acc.write acc.read) Bool.true →
            IsaWitness.Std.Leak.SizeOK n →
              IsaWitness.Std.Mem.Store.inQuantity16 va n →
                IsaWitness.Std.Leak.TypedMem.Access va n acc wr :=
  @_root_.IsaWitness.Std.Leak.TypedMem.Access.of_quantity

theorem page_of_quantity :
    ∀ [inst : IsaWitness.ModelIface.Step.StepFacts]
      [st : IsaWitness.ModelIface.Arch.S3Straddle.Facts] {va : BitVec (64 : Nat)} {n : Nat},
      IsaWitness.Std.Leak.SizeOK n →
        IsaWitness.Std.Mem.Store.inQuantity16 va n →
          LE.le.{0} (HAdd.hAdd.{0, 0, 0} (HMod.hMod.{0, 0, 0} va.toNat (4096 : Nat)) n)
            (4096 : Nat) :=
  @_root_.IsaWitness.Std.Leak.TypedMem.page_of_quantity

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.TypedMemBounds
