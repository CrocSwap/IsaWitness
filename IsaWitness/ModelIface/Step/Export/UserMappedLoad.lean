/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.MappedScope
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.MappedStore
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.MappedLoadScope.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.MappedCore
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.MappedLoadScope
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.LoadRead2
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.MappedStore.Defs
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedLoadRun

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.UserMappedLoad
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem mapped_load_run :
    ∀ [inst : IsaWitness.ModelIface.ModelFacts.ForArch]
      [h : @IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.LoadRead2.Facts inst],
      @Exists.{1} ArmFull.AccessDescriptor fun (acc : ArmFull.AccessDescriptor) =>
        @Exists.{1} (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
          fun (v : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) =>
          @Exists.{1} IsaWitness.Std.State fun (t : IsaWitness.Std.State) =>
            And (IsaWitness.Std.Mem.Store.DataLoadAcc acc)
              (And
                (IsaWitness.Std.Translate.InScope IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start
                  (BitVec.ofNat (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                    (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                  acc IsaWitness.ModelIface.Step.Leak.L3A.Mapped.config)
                (And
                  (@Eq.{1}
                    (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                      (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                        Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                      (BitVec
                        (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                          (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                          (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))
                    (@IsaWitness.Std.Mem.Call.run
                      (BitVec
                        (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                          (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                          (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                      (IsaWitness.Std.Mem.Call.read
                        (BitVec.ofNat
                          (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                        (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))) acc)
                      IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start)
                    (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
                      (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                        Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                      (BitVec
                        (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                          (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                          (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                      v t))
                  (And
                    (@Eq.{1} ArmFull.Regs
                      (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                        Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull t)
                      (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                        Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                        IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start))
                    (And
                      (@Eq.{1}
                        (@Std.ExtHashMap.{0, 0} Nat
                          (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                          (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat) instHashableNat)
                        (@Sail.ConcurrencyInterfaceV1.SequentialState.mem ArmFull.Regs
                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                          t)
                        (@Sail.ConcurrencyInterfaceV1.SequentialState.mem ArmFull.Regs
                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                          IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start))
                      (∀ (i : Nat),
                        @LT.lt.{0} Nat instLTNat i
                            (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))) →
                          @Eq.{1}
                            (Option.{0}
                              (BitVec
                                (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                            (@Std.ExtHashMap.get?.{0, 0} Nat
                              (BitVec
                                (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                              (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat) instHashableNat
                              (@Std.instEquivBEqOfLawfulOrderBEqOfIsPreorder.{0} Nat
                                (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat) instLENat
                                Nat.instLawfulOrderBEq Lean.Grind.instIsPreorderNat)
                              (@instLawfulHashableOfLawfulBEq.{0} Nat
                                (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat) instHashableNat
                                Nat.instLawfulBEq)
                              (@Sail.ConcurrencyInterfaceV1.SequentialState.mem ArmFull.Regs
                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                ArmFull.instArch_armFull
                                IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start)
                              (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
                                (@OfNat.ofNat.{0} Nat (nat_lit 131072)
                                  (instOfNatNat (nat_lit 131072)))
                                i))
                            (@Option.some.{0}
                              (BitVec
                                (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                              (@BitVec.extractLsb'
                                (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                                  (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))) i)
                                (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                                v))))))) :=
  @_root_.IsaWitness.ModelIface.Step.Leak.L3A.Mapped.mapped_load_run

end IsaWitness.ModelIface.Step.Export.UserMappedLoad
