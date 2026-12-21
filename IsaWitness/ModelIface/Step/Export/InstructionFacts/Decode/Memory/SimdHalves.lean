/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T1
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Shims
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdHalves

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.SimdHalves
set_option autoImplicit false

theorem simdHalf_memPremises :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {s t : IsaWitness.Std.State} {va : BitVec (64 : Nat)}
      {acc : ArmFull.AccessDescriptor} {c : IsaWitness.Std.Translate.Cfg},
      IsaWitness.Std.Translate.InScope s va acc c →
        IsaWitness.Std.Mem.Store.MemPremises s →
          Eq.{1} t.regs s.regs → IsaWitness.Std.Mem.Store.MemPremises t :=
  @_root_.IsaWitness.Std.Translate.Proof.simdHalf_memPremises

theorem simdHalf_quantities :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {va : BitVec (64 : Nat)},
      Eq.{1} (HMod.hMod.{0, 0, 0} va.toNat (8 : Nat)) (0 : Nat) →
        And (IsaWitness.Std.Mem.Store.inQuantity16 va (8 : Nat))
          (IsaWitness.Std.Mem.Store.inQuantity16 (Sail.BitVec.addInt va (8 : Int)) (8 : Nat)) :=
  @_root_.IsaWitness.Std.Translate.Proof.simdHalf_quantities

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.SimdHalves
