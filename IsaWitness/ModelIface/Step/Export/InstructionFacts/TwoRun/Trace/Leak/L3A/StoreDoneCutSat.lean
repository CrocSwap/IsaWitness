/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import IsaWitness.Base.Interface.ByteLog
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreOrd
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.FaultCutDefs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.MappedStore.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.StoreDoneCutSat.Defs
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.StoreDoneCutSat

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.StoreDoneCutSat
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem mapped_store_done :
    ∀ [inst : IsaWitness.ModelIface.ModelFacts.ForArch]
      [@IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreOrd.Facts inst]
      [ft : @IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts inst],
      IsaWitness.ModelIface.Step.Leak.L3A.Mapped.MappedWriteBytes →
        @Exists.{1} IsaWitness.Std.State fun (t : IsaWitness.Std.State) =>
          And
            (@Eq.{1}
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
                Unit Unit.unit t))
            (IsaWitness.Std.Leak.MemDoneCut IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start t
              (@List.cons.{0}
                (Prod.{0, 0} Bool
                  (Prod.{0, 0}
                    (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Nat))
                (@Prod.mk.{0, 0} Bool
                  (Prod.{0, 0}
                    (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Nat)
                  Bool.true
                  (@Prod.mk.{0, 0}
                    (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))) Nat
                    (BitVec.ofNat (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                      (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                    (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                (@List.nil.{0}
                  (Prod.{0, 0} Bool
                    (Prod.{0, 0}
                      (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      Nat))))
              (@IsaWitness.Std.ByteLog.byteWrites
                (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (BitVec.ofNat (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                  (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                (BitVec.ofNat (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                  (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) :=
  @_root_.IsaWitness.ModelIface.Step.Leak.L3A.Mapped.mapped_store_done

theorem store_done_cut_sat :
    ∀ [inst : IsaWitness.ModelIface.ModelFacts.ForArch]
      [@IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreOrd.Facts inst]
      [ft : @IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts inst],
      IsaWitness.ModelIface.Step.Leak.L3A.Mapped.MappedWriteBytes →
        @Exists.{1} IsaWitness.Std.State fun (s : IsaWitness.Std.State) =>
          @Exists.{1} IsaWitness.Std.State fun (t : IsaWitness.Std.State) =>
            @Exists.{1} ArmFull.AccessDescriptor fun (acc : ArmFull.AccessDescriptor) =>
              And
                (@Eq.{1}
                  (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                    (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                    Unit)
                  (@IsaWitness.Std.Mem.Call.run Unit
                    (IsaWitness.Std.Mem.Call.writePO
                      (BitVec.ofNat (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                        (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                      (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))) acc Bool.false
                      Bool.false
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
                    s)
                  (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
                    (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                    Unit Unit.unit t))
                (IsaWitness.Std.Leak.MemDoneCut s t
                  (@List.cons.{0}
                    (Prod.{0, 0} Bool
                      (Prod.{0, 0}
                        (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        Nat))
                    (@Prod.mk.{0, 0} Bool
                      (Prod.{0, 0}
                        (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        Nat)
                      Bool.true
                      (@Prod.mk.{0, 0}
                        (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        Nat
                        (BitVec.ofNat
                          (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                          (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                        (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                    (@List.nil.{0}
                      (Prod.{0, 0} Bool
                        (Prod.{0, 0}
                          (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          Nat))))
                  (@IsaWitness.Std.ByteLog.byteWrites
                    (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                    (BitVec.ofNat (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                      (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                    (BitVec.ofNat (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                      (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                    (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))) :=
  @_root_.IsaWitness.ModelIface.Step.Leak.L3A.Mapped.store_done_cut_sat

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.StoreDoneCutSat
