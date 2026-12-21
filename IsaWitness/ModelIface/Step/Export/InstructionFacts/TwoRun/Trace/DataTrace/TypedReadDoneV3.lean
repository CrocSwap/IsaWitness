/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0009
public import ArmFull.Fn.M0196
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.Cycle.Interface.UserMemFetch
public import IsaWitness.Cycle.Interface.Vocab
public import IsaWitness.ModelIface.Arch.Interface.S3Straddle
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.FlatDefs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.OrderedCutV3Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.ReadContract.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TraceBytes
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedReadDoneV3

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.TypedReadDoneV3
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem memRead_doneCutV3 :
    ∀ [inst : IsaWitness.ModelIface.Step.StepFacts]
      [@IsaWitness.ModelIface.Arch.S3Straddle.Facts
          (@IsaWitness.ModelIface.Step.StepFacts.ModelFacts_ForArch inst)]
      {D : IsaWitness.Std.State → Prop},
      IsaWitness.Std.Leak.TypedMem.ReadContract D →
        ∀ {W : IsaWitness.Std.Footprint} {sX : IsaWitness.Std.State},
          IsaWitness.Std.Cycle.Proof.WriteFpOK W →
            @Eq.{1} (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                      sX).PSTATE.nRW
                (BitVec.ofNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                  (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) →
              IsaWitness.Std.Cycle.DataMemoryBacked sX →
                IsaWitness.Std.Mem.Store.MemPremises sX →
                  @Eq.{1} (Option.{0} ArmFull.Regime)
                      (@IsaWitness.Std.Translate.runVal ArmFull.Regime
                        (ArmFull.Functions.TranslationRegime ArmFull.Functions.EL0) sX)
                      (@Option.some.{0} ArmFull.Regime ArmFull.Regime.Regime_EL20) →
                    IsaWitness.Std.Leak.WBMap sX →
                      ∀ {s t : IsaWitness.Std.State}
                        {va :
                          BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))}
                        {n : Nat} {acc : ArmFull.AccessDescriptor} {pair : Bool}
                        {v :
                          BitVec
                            (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n
                              (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))},
                        IsaWitness.Std.Leak.ReadReady s va acc n pair →
                          D s →
                            Or
                                (@Eq.{1}
                                  (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull)
                                    (BitVec
                                      (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                        (@instHMul.{0} Nat instMulNat) n
                                        (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                          (instOfNatNat (nat_lit 8))))))
                                  (@IsaWitness.Std.Mem.Call.run
                                    (BitVec
                                      (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                        (@instHMul.{0} Nat instMulNat) n
                                        (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                          (instOfNatNat (nat_lit 8)))))
                                    (IsaWitness.Std.Mem.Call.readP va n acc pair) s)
                                  (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
                                    (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                      Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                      ArmFull.instArch_armFull)
                                    (BitVec
                                      (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                        (@instHMul.{0} Nat instMulNat) n
                                        (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                          (instOfNatNat (nat_lit 8)))))
                                    v t))
                                (And (@Eq.{1} Bool pair Bool.false)
                                  (@Eq.{1}
                                    (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                                      (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                        Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                        ArmFull.instArch_armFull)
                                      (BitVec
                                        (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                          (@instHMul.{0} Nat instMulNat) n
                                          (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                            (instOfNatNat (nat_lit 8))))))
                                    (@IsaWitness.Std.Mem.Call.run
                                      (BitVec
                                        (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                          (@instHMul.{0} Nat instMulNat) n
                                          (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                            (instOfNatNat (nat_lit 8)))))
                                      (IsaWitness.Std.Mem.Call.read va n acc) s)
                                    (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
                                      (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                                        Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                        ArmFull.instArch_armFull)
                                      (BitVec
                                        (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                          (@instHMul.{0} Nat instMulNat) n
                                          (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                            (instOfNatNat (nat_lit 8)))))
                                      (@cast.{1}
                                        (BitVec
                                          (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                            (@instHMul.{0} Nat instMulNat) n
                                            (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                              (instOfNatNat (nat_lit 8)))))
                                        (BitVec
                                          (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                            (@instHMul.{0} Nat instMulNat) n
                                            (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                              (instOfNatNat (nat_lit 8)))))
                                        rfl
                                        v)
                                      t))) →
                              IsaWitness.Std.Cycle.Proof.ExecInvW W sX s →
                                And (IsaWitness.Std.Cycle.Proof.ExecInvW W sX t)
                                  (And
                                    (IsaWitness.Std.Leak.MemFaultCutV3 s t
                                      (@List.cons.{0}
                                        (Prod.{0, 0} Bool
                                          (Prod.{0, 0}
                                            (BitVec
                                              (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                                (instOfNatNat (nat_lit 64))))
                                            Nat))
                                        (@Prod.mk.{0, 0} Bool
                                          (Prod.{0, 0}
                                            (BitVec
                                              (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                                (instOfNatNat (nat_lit 64))))
                                            Nat)
                                          Bool.false
                                          (@Prod.mk.{0, 0}
                                            (BitVec
                                              (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                                (instOfNatNat (nat_lit 64))))
                                            Nat va n))
                                        (@List.nil.{0}
                                          (Prod.{0, 0} Bool
                                            (Prod.{0, 0}
                                              (BitVec
                                                (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                                  (instOfNatNat (nat_lit 64))))
                                              Nat))))
                                      (@List.length.{0} IsaWitness.Std.Leak.VByte
                                        (IsaWitness.Std.Leak.accBytes
                                          (@List.cons.{0}
                                            (Prod.{0, 0} Bool
                                              (Prod.{0, 0}
                                                (BitVec
                                                  (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                                    (instOfNatNat (nat_lit 64))))
                                                Nat))
                                            (@Prod.mk.{0, 0} Bool
                                              (Prod.{0, 0}
                                                (BitVec
                                                  (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                                    (instOfNatNat (nat_lit 64))))
                                                Nat)
                                              Bool.false
                                              (@Prod.mk.{0, 0}
                                                (BitVec
                                                  (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                                    (instOfNatNat (nat_lit 64))))
                                                Nat va n))
                                            (@List.nil.{0}
                                              (Prod.{0, 0} Bool
                                                (Prod.{0, 0}
                                                  (BitVec
                                                    (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                                      (instOfNatNat (nat_lit 64))))
                                                  Nat))))))
                                      (@List.nil.{0}
                                        (Prod.{0, 0}
                                          (BitVec
                                            (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                              (instOfNatNat (nat_lit 64))))
                                          (BitVec
                                            (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                              (instOfNatNat (nat_lit 8)))))))
                                    (∀ (i : Nat),
                                      @LT.lt.{0} Nat instLTNat i n →
                                        @Eq.{1}
                                          (Option.{0}
                                            (BitVec
                                              (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                (instOfNatNat (nat_lit 8)))))
                                          (IsaWitness.Std.Translate.el0ReadByte? s
                                            (@HAdd.hAdd.{0, 0, 0}
                                              (BitVec
                                                (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                                  (instOfNatNat (nat_lit 64))))
                                              (BitVec
                                                (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                                  (instOfNatNat (nat_lit 64))))
                                              (BitVec
                                                (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                                  (instOfNatNat (nat_lit 64))))
                                              (@instHAdd.{0}
                                                (BitVec
                                                  (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                                    (instOfNatNat (nat_lit 64))))
                                                (@BitVec.instAdd
                                                  (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                                    (instOfNatNat (nat_lit 64)))))
                                              va
                                              (BitVec.ofNat
                                                (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                                  (instOfNatNat (nat_lit 64)))
                                                i)))
                                          (@Option.some.{0}
                                            (BitVec
                                              (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                (instOfNatNat (nat_lit 8))))
                                            (@BitVec.extractLsb'
                                              (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                (@instHMul.{0} Nat instMulNat) n
                                                (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                  (instOfNatNat (nat_lit 8))))
                                              (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                                (@instHMul.{0} Nat instMulNat)
                                                (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                  (instOfNatNat (nat_lit 8)))
                                                i)
                                              (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                (instOfNatNat (nat_lit 8)))
                                              v)))) :=
  @_root_.IsaWitness.Std.Leak.TypedMem.ReadContract.memRead_doneCutV3

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.TypedReadDoneV3
