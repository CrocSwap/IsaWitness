/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0956
public import ArmFull.Fn.M1246
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.TwoRun.Trace.StxrFail.Insn.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.StxrFail.Insn.Observation
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.StxrFail.Insn

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.StxrFail.Insn
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem stxr_store_split :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {acqrel : Bool} {datasize elsize n : Nat}
      {pair : Bool} {regsize : Nat} {rn_unknown rt_unknown : Bool} {rs rt rt2 : Nat}
      {tagchecked : Bool} {st fin : IsaWitness.Std.State},
      @Eq.{1}
          (EStateM.Result.{0} (Sail.Error ArmFull.exception)
            (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
            Unit)
          (ArmFull.Functions.execute_aarch64_instrs_memory_exclusive_single acqrel datasize elsize
            ArmFull.MemOp.MemOp_STORE n pair regsize rn_unknown rt_unknown rs rt rt2 tagchecked st)
          (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
            (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
            Unit Unit.unit fin) →
        @Exists.{1}
          (Prod.{0, 0} (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
            (Prod.{0, 0} ArmFull.AccessDescriptor (BitVec datasize)))
          fun
            (p :
              Prod.{0, 0} (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                (Prod.{0, 0} ArmFull.AccessDescriptor (BitVec datasize))) =>
          @Exists.{1} IsaWitness.Std.State fun (u : IsaWitness.Std.State) =>
            @Exists.{1} Bool fun (b : Bool) =>
              @Exists.{1} IsaWitness.Std.State fun (v : IsaWitness.Std.State) =>
                And
                  (@Eq.{1}
                    (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                      (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                        Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                      (Prod.{0, 0}
                        (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (Prod.{0, 0} ArmFull.AccessDescriptor (BitVec datasize))))
                    (IsaWitness.Std.Leak.StxrFail.stxrPre acqrel datasize n pair rn_unknown
                      rt_unknown rt rt2 tagchecked st)
                    (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
                      (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                        Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                      (Prod.{0, 0}
                        (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                        (Prod.{0, 0} ArmFull.AccessDescriptor (BitVec datasize)))
                      p u))
                  (And
                    (@Eq.{1}
                      (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                        (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                        Bool)
                      (ArmFull.Functions.AArch64_ExclusiveMonitorsPass
                        (@Prod.fst.{0, 0}
                          (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (Prod.{0, 0} ArmFull.AccessDescriptor (BitVec datasize)) p)
                        (@Nat.cast.{0} Int instNatCastInt
                          (Sail.Int.toNatChecked
                            ((@Nat.cast.{0} Int instNatCastInt datasize).ediv
                              (@OfNat.ofNat.{0} Int (nat_lit 8) (@instOfNat (nat_lit 8))))))
                        u)
                      (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
                        (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                          Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull)
                        Bool b v))
                    (And
                      (@Eq.{1}
                        (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                          (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                            Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                            ArmFull.instArch_armFull)
                          Unit)
                        (IsaWitness.Std.Leak.StxrFail.stxrTail acqrel datasize rs
                          (@Prod.fst.{0, 0}
                            (BitVec
                              (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (Prod.{0, 0} ArmFull.AccessDescriptor (BitVec datasize)) p)
                          (@Prod.fst.{0, 0} ArmFull.AccessDescriptor (BitVec datasize)
                            (@Prod.snd.{0, 0}
                              (BitVec
                                (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (Prod.{0, 0} ArmFull.AccessDescriptor (BitVec datasize)) p))
                          (@Prod.snd.{0, 0} ArmFull.AccessDescriptor (BitVec datasize)
                            (@Prod.snd.{0, 0}
                              (BitVec
                                (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                              (Prod.{0, 0} ArmFull.AccessDescriptor (BitVec datasize)) p))
                          b v)
                        (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
                          (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                            Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                            ArmFull.instArch_armFull)
                          Unit Unit.unit fin))
                      (And
                        (@Eq.{1}
                          (Prod.{0, 0} ArmFull.Regs
                            (Prod.{0, 0}
                              (@Std.ExtHashMap.{0, 0} Nat
                                (BitVec
                                  (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                                (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat) instHashableNat)
                              (Prod.{0, 0} Unit
                                (Array.{0}
                                  (@Sail.ConcurrencyInterfaceV1.Event ArmFull.instArch_armFull)))))
                          (IsaWitness.Std.Leak.StxrFail.rmteObs u)
                          (IsaWitness.Std.Leak.StxrFail.rmteObs st))
                        (@Eq.{1} Bool b Bool.false →
                          @Eq.{1}
                            (Array.{0}
                              (@Sail.ConcurrencyInterfaceV1.Event ArmFull.instArch_armFull))
                            (@Sail.ConcurrencyInterfaceV1.SequentialState.events ArmFull.Regs
                              Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                              ArmFull.instArch_armFull fin)
                            (@Sail.ConcurrencyInterfaceV1.SequentialState.events ArmFull.Regs
                              Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                              ArmFull.instArch_armFull v))))) :=
  @_root_.IsaWitness.Std.Leak.StxrFail.stxr_store_split

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.StxrFail.Insn
