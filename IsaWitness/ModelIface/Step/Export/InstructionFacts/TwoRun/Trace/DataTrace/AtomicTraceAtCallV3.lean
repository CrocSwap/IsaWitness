/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0000
public import ArmFull.Fn.M0049
public import ArmFull.Fn.M0169
public import ArmFull.Fn.M0242
public import IsaWitness.Cycle.Interface.UserDataTraceV2
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Interface.Observation
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.AtomicFailFrame.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.CycleExplicitV2.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.OrderedCutV3Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TraceBytes
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TypedMemDefs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.DataVATraceV3
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.AtomicTraceAtCallV3

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.AtomicTraceAtCallV3
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem atomic_write_path_traceV3 :
    ∀ {s u1 u2 t : IsaWitness.Std.State}
      {va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))} {n : Nat}
      {acc : ArmFull.AccessDescriptor} {ad : ArmFull.AddressDescriptor}
      {ti : Option.{0} ArmFull.TranslationInfo} {retR retW : ArmFull.PhysMemRetStatus}
      {old cmp newv :
        BitVec
          (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
            (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))) n)},
      IsaWitness.Std.Leak.isReleaseAccType acc →
        @Eq.{1} (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            ad.vaddress va →
          IsaWitness.Std.Leak.EventsPrefix s u1 →
            @Eq.{1} (List.{0} (Prod.{0, 0} (Option.{0} Nat) (Prod.{0, 0} Nat Bool)))
                (IsaWitness.Std.Leak.dataVATraceV3 (IsaWitness.Std.Leak.eventDelta s u1))
                (@List.nil.{0} (Prod.{0, 0} (Option.{0} Nat) (Prod.{0, 0} Nat Bool))) →
              @Eq.{1} Bool
                  (@BEq.beq.{0}
                    (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 40) (instOfNatNat (nat_lit 40))))
                    (@instBEqOfDecidableEq.{0}
                      (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 40) (instOfNatNat (nat_lit 40))))
                      (@instDecidableEqBitVec
                        (@OfNat.ofNat.{0} Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))))
                    (@Sail.BitVec.castWidth
                      (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
                        (@HSub.hSub.{0, 0, 0} Nat Nat Nat (@instHSub.{0} Nat instSubNat)
                          (@OfNat.ofNat.{0} Nat (nat_lit 55) (instOfNatNat (nat_lit 55)))
                          (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16))))
                        (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                      (@OfNat.ofNat.{0} Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))
                      (@Sail.BitVec.extractLsb
                        (@OfNat.ofNat.{0} Nat (nat_lit 56) (instOfNatNat (nat_lit 56)))
                        ad.paddress.address
                        (@OfNat.ofNat.{0} Nat (nat_lit 55) (instOfNatNat (nat_lit 55)))
                        (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))))
                    (@Sail.BitVec.castWidth
                      (@OfNat.ofNat.{0} Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))
                      (@OfNat.ofNat.{0} Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))
                      (@ArmFull.Functions.ZeroExtend1
                        (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))
                        (@OfNat.ofNat.{0} Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))
                        ArmFull.Functions.GIC_BASE)))
                  Bool.false →
                @Eq.{1} Bool
                    (@BEq.beq.{0}
                      (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 40) (instOfNatNat (nat_lit 40))))
                      (@instBEqOfDecidableEq.{0}
                        (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 40) (instOfNatNat (nat_lit 40))))
                        (@instDecidableEqBitVec
                          (@OfNat.ofNat.{0} Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))))
                      (@Sail.BitVec.castWidth
                        (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
                          (@HSub.hSub.{0, 0, 0} Nat Nat Nat (@instHSub.{0} Nat instSubNat)
                            (@OfNat.ofNat.{0} Nat (nat_lit 55) (instOfNatNat (nat_lit 55)))
                            (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16))))
                          (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                        (@OfNat.ofNat.{0} Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))
                        (@Sail.BitVec.extractLsb
                          (@OfNat.ofNat.{0} Nat (nat_lit 56) (instOfNatNat (nat_lit 56)))
                          ad.paddress.address
                          (@OfNat.ofNat.{0} Nat (nat_lit 55) (instOfNatNat (nat_lit 55)))
                          (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))))
                      (@Sail.BitVec.castWidth
                        (@OfNat.ofNat.{0} Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))
                        (@OfNat.ofNat.{0} Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))
                        (@ArmFull.Functions.ZeroExtend1
                          (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))
                          (@OfNat.ofNat.{0} Nat (nat_lit 40) (instOfNatNat (nat_lit 40)))
                          ArmFull.Functions.UART_BASE)))
                    Bool.false →
                  @Eq.{1}
                      (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                        (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.instArch_armFull
                          ArmFull.Regs Sail.ConcurrencyInterfaceV1.oracleChoiceSource)
                        (Prod.{0, 0} ArmFull.PhysMemRetStatus
                          (BitVec
                            (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                              (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))) n))))
                      (ArmFull.Functions.PhysMemRead ad n { acc with relsc := false } ti u1)
                      (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
                        (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.instArch_armFull
                          ArmFull.Regs Sail.ConcurrencyInterfaceV1.oracleChoiceSource)
                        (Prod.{0, 0} ArmFull.PhysMemRetStatus
                          (BitVec
                            (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                              (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))) n)))
                        (@Prod.mk.{0, 0} ArmFull.PhysMemRetStatus
                          (BitVec
                            (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                              (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))) n))
                          retR old)
                        u2) →
                    @ite.{1} Prop
                        (@Eq.{1} Bool
                          (@IsaWitness.Std.Leak.TypedMem.atomicCmpFail
                            (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                              (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))) n)
                            acc.modop cmp old)
                          Bool.true)
                        (instDecidableEqBool
                          (@IsaWitness.Std.Leak.TypedMem.atomicCmpFail
                            (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
                              (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))) n)
                            acc.modop cmp old)
                          Bool.true)
                        (@Eq.{1}
                          (Array.{0} (@Sail.ConcurrencyInterfaceV1.Event ArmFull.instArch_armFull))
                          (@Sail.ConcurrencyInterfaceV1.SequentialState.events ArmFull.instArch_armFull
                            ArmFull.Regs Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                            t)
                          (@Sail.ConcurrencyInterfaceV1.SequentialState.events ArmFull.instArch_armFull
                            ArmFull.Regs Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                            u2))
                        (@Exists.{1} IsaWitness.Std.State fun (v : IsaWitness.Std.State) =>
                          And
                            (@Eq.{1}
                              (Array.{0}
                                (@Sail.ConcurrencyInterfaceV1.Event ArmFull.instArch_armFull))
                              (@Sail.ConcurrencyInterfaceV1.SequentialState.events ArmFull.instArch_armFull
                                ArmFull.Regs
                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource v)
                              (@Sail.ConcurrencyInterfaceV1.SequentialState.events ArmFull.instArch_armFull
                                ArmFull.Regs
                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource u2))
                            (@Eq.{1}
                              (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                                (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.instArch_armFull
                                  ArmFull.Regs
                                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource)
                                ArmFull.PhysMemRetStatus)
                              (ArmFull.Functions.PhysMemWrite ad n { acc with acqsc := false }
                                ti newv v)
                              (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
                                (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.instArch_armFull
                                  ArmFull.Regs
                                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource)
                                ArmFull.PhysMemRetStatus retW t))) →
                      And (IsaWitness.Std.Leak.EventsPrefix s t)
                        (And
                          (@Eq.{1} (List.{0} (Prod.{0, 0} (Option.{0} Nat) (Prod.{0, 0} Nat Bool)))
                            (IsaWitness.Std.Leak.dataVATraceV3
                              (IsaWitness.Std.Leak.eventDelta s t))
                            (@List.cons.{0} (Prod.{0, 0} (Option.{0} Nat) (Prod.{0, 0} Nat Bool))
                              (@Prod.mk.{0, 0} (Option.{0} Nat) (Prod.{0, 0} Nat Bool)
                                (@Option.some.{0} Nat
                                  (@BitVec.toNat
                                    (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                                    va))
                                (@Prod.mk.{0, 0} Nat Bool n Bool.false))
                              (@ite.{1}
                                (List.{0} (Prod.{0, 0} (Option.{0} Nat) (Prod.{0, 0} Nat Bool)))
                                (@Eq.{1} Bool
                                  (@IsaWitness.Std.Leak.TypedMem.atomicCmpFail
                                    (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                      (@instHMul.{0} Nat instMulNat)
                                      (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                                      n)
                                    acc.modop cmp old)
                                  Bool.true)
                                (instDecidableEqBool
                                  (@IsaWitness.Std.Leak.TypedMem.atomicCmpFail
                                    (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                      (@instHMul.{0} Nat instMulNat)
                                      (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))
                                      n)
                                    acc.modop cmp old)
                                  Bool.true)
                                (@List.nil.{0}
                                  (Prod.{0, 0} (Option.{0} Nat) (Prod.{0, 0} Nat Bool)))
                                (@List.cons.{0}
                                  (Prod.{0, 0} (Option.{0} Nat) (Prod.{0, 0} Nat Bool))
                                  (@Prod.mk.{0, 0} (Option.{0} Nat) (Prod.{0, 0} Nat Bool)
                                    (@Option.some.{0} Nat
                                      (@BitVec.toNat
                                        (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                          (instOfNatNat (nat_lit 64)))
                                        va))
                                    (@Prod.mk.{0, 0} Nat Bool n Bool.true))
                                  (@List.nil.{0}
                                    (Prod.{0, 0} (Option.{0} Nat) (Prod.{0, 0} Nat Bool)))))))
                          (And
                            (@Eq.{1}
                              (List.{0} (Prod.{0, 0} (Option.{0} Nat) (Prod.{0, 0} Nat Bool)))
                              (IsaWitness.Std.Leak.dataVATraceV2
                                (IsaWitness.Std.Leak.eventDelta s t))
                              (@List.cons.{0} (Prod.{0, 0} (Option.{0} Nat) (Prod.{0, 0} Nat Bool))
                                (@Prod.mk.{0, 0} (Option.{0} Nat) (Prod.{0, 0} Nat Bool)
                                  (@Option.some.{0} Nat
                                    (@BitVec.toNat
                                      (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                        (instOfNatNat (nat_lit 64)))
                                      va))
                                  (@Prod.mk.{0, 0} Nat Bool n Bool.false))
                                (@ite.{1}
                                  (List.{0} (Prod.{0, 0} (Option.{0} Nat) (Prod.{0, 0} Nat Bool)))
                                  (@Eq.{1} Bool
                                    (@IsaWitness.Std.Leak.TypedMem.atomicCmpFail
                                      (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                        (@instHMul.{0} Nat instMulNat)
                                        (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                          (instOfNatNat (nat_lit 8)))
                                        n)
                                      acc.modop cmp old)
                                    Bool.true)
                                  (instDecidableEqBool
                                    (@IsaWitness.Std.Leak.TypedMem.atomicCmpFail
                                      (@HMul.hMul.{0, 0, 0} Nat Nat Nat
                                        (@instHMul.{0} Nat instMulNat)
                                        (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                          (instOfNatNat (nat_lit 8)))
                                        n)
                                      acc.modop cmp old)
                                    Bool.true)
                                  (@List.nil.{0}
                                    (Prod.{0, 0} (Option.{0} Nat) (Prod.{0, 0} Nat Bool)))
                                  (@List.cons.{0}
                                    (Prod.{0, 0} (Option.{0} Nat) (Prod.{0, 0} Nat Bool))
                                    (@Prod.mk.{0, 0} (Option.{0} Nat) (Prod.{0, 0} Nat Bool)
                                      (@Option.some.{0} Nat
                                        (@BitVec.toNat
                                          (@OfNat.ofNat.{0} Nat (nat_lit 64)
                                            (instOfNatNat (nat_lit 64)))
                                          va))
                                      (@Prod.mk.{0, 0} Nat Bool n Bool.true))
                                    (@List.nil.{0}
                                      (Prod.{0, 0} (Option.{0} Nat) (Prod.{0, 0} Nat Bool)))))))
                            (And
                              (IsaWitness.Std.Cycle.Proof.NoSveDataEventsV2
                                (IsaWitness.Std.Leak.eventDelta s t))
                              (@Eq.{1} (List.{0} IsaWitness.Std.Leak.VByte)
                                (IsaWitness.Std.Leak.runBytesV3 s t)
                                (IsaWitness.Std.Leak.runBytes s t))))) :=
  @_root_.IsaWitness.Std.Leak.TypedMem.atomic_write_path_traceV3

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.AtomicTraceAtCallV3
