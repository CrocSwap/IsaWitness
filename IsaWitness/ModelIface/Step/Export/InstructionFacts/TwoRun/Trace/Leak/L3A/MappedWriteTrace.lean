/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreOrd
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.OrderedCutV3Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TraceBytes
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.MappedStore.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.MappedWriteTrace.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.StoreDoneCutSat.Defs
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedWriteTrace

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedWriteTrace
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem mapped_write_bytes :
    ∀ [inst : IsaWitness.ModelIface.ModelFacts.ForArch]
      [@IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreOrd.Facts inst],
      IsaWitness.ModelIface.Step.Leak.L3A.Mapped.MappedWriteSteps →
        IsaWitness.ModelIface.Step.Leak.L3A.Mapped.MappedWriteBytes :=
  @_root_.IsaWitness.ModelIface.Step.Leak.L3A.Mapped.mapped_write_bytes

theorem mapped_write_both :
    ∀ [inst : IsaWitness.ModelIface.ModelFacts.ForArch]
      [@IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreOrd.Facts inst],
      IsaWitness.ModelIface.Step.Leak.L3A.Mapped.MappedWriteSteps →
        ∀
          (t :
            @Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull),
          @Eq.{1}
              (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                Unit)
              (@IsaWitness.Std.Mem.Call.run Unit
                (IsaWitness.Std.Mem.Call.writePO
                  (BitVec.ofNat (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                    (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                  (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                  IsaWitness.ModelIface.Step.Leak.L3A.Mapped.storeAcc Bool.false Bool.false
                  (@OfNat.ofNat.{0}
                    (BitVec
                      (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                        (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                        (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                    (nat_lit 0)
                    (@BitVec.instOfNat
                      (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                        (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                        (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                      (nat_lit 0))))
                IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start)
              (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
                (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                Unit Unit.unit t) →
            And
              (@Eq.{1} (List.{0} IsaWitness.Std.Leak.VByte)
                (IsaWitness.Std.Leak.runBytesV3 IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start t)
                (IsaWitness.Std.Leak.runBytes IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start t))
              (∀ (b : IsaWitness.Std.Leak.VByte),
                Iff
                  (@Membership.mem.{0, 0} IsaWitness.Std.Leak.VByte
                    (List.{0} IsaWitness.Std.Leak.VByte)
                    (@List.instMembership.{0} IsaWitness.Std.Leak.VByte)
                    (IsaWitness.Std.Leak.runBytesV3
                      IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start t)
                    b)
                  (@Membership.mem.{0, 0} IsaWitness.Std.Leak.VByte
                    (List.{0} IsaWitness.Std.Leak.VByte)
                    (@List.instMembership.{0} IsaWitness.Std.Leak.VByte)
                    (IsaWitness.Std.Leak.accBytes
                      (@List.cons.{0}
                        (Prod.{0, 0} Bool
                          (Prod.{0, 0}
                            (BitVec
                              (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            Nat))
                        (@Prod.mk.{0, 0} Bool
                          (Prod.{0, 0}
                            (BitVec
                              (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            Nat)
                          Bool.true
                          (@Prod.mk.{0, 0}
                            (BitVec
                              (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            Nat
                            (BitVec.ofNat
                              (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                              (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                            (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                        (@List.nil.{0}
                          (Prod.{0, 0} Bool
                            (Prod.{0, 0}
                              (BitVec
                                (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              Nat)))))
                    b)) :=
  @_root_.IsaWitness.ModelIface.Step.Leak.L3A.Mapped.mapped_write_both

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedWriteTrace
