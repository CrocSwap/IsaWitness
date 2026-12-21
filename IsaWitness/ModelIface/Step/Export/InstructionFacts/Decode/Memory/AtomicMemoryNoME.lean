/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0009
public import ArmFull.Fn.M0152
public import ArmFull.Fn.M0216
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Decode.Memory.MemoryAlignmentFaultDefs
public import IsaWitness.ModelIface.Step.Shims
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.AtomicMemoryNoME

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.AtomicMemoryNoME
set_option autoImplicit false

theorem exclusiveAtomicAlignment_run :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {s t : IsaWitness.Std.State} {va : BitVec (64 : Nat)}
      {acc : ArmFull.AccessDescriptor} {n : Nat},
      Eq.{1} s.regs.PSTATE.EL ArmFull.Functions.EL0 →
        IsaWitness.Std.Regime.noAArch32Above s.regs →
          Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_AA64EL0) Bool.true →
            IsaWitness.Std.Mem.Store.MemPremises s →
              Eq.{1} acc.acctype ArmFull.AccessType.AccessType_GPR →
                Eq.{1} acc.rcw Bool.false →
                  Eq.{1} acc.ls64 Bool.false →
                    Eq.{1} (acc.exclusive.or acc.atomicop) Bool.true →
                      LE.le.{0} n (16 : Nat) →
                        IsaWitness.Std.Translate.Proof.Frame s t →
                          IsaWitness.Std.Translate.Proof.Runs
                            (ite.{1}
                              (Eq.{1} (ArmFull.Functions.IsAligned__1 va (Nat.cast.{0} n)).not
                                Bool.true)
                              (ArmFull.Functions.AArch64_UnalignedAccessFaults acc va
                                (Nat.cast.{0} n))
                              (Pure.pure.{0, 0} Bool.false))
                            t fun (b : Bool) (u : IsaWitness.Std.State) =>
                            And
                              (Eq.{1} b
                                ((ArmFull.Functions.IsAligned__1 va (Nat.cast.{0} n)).not.and
                                  (IsaWitness.Std.Translate.Proof.inQuantity16Flag va n).not))
                              (IsaWitness.Std.Translate.Proof.Frame t u) :=
  @_root_.IsaWitness.Std.Mem.Store.Atomic.exclusiveAtomicAlignment_run

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.AtomicMemoryNoME
