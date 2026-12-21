/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M1093
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Shims
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.ReadSuccess

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.ReadSuccess
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem readPostOfSuccess :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {s t : IsaWitness.Std.State}
      {va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))} {n : Nat}
      {v :
        BitVec
          (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n
            (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))}
      {acc : ArmFull.AccessDescriptor} {c : IsaWitness.Std.Translate.Cfg} {aligned pair : Bool},
      IsaWitness.Std.Translate.InScope s va acc c →
        Or (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
            (Or (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
              (Or (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))
                (Or (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                  (@Eq.{1} Nat n
                    (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16))))))) →
          IsaWitness.Std.Mem.Store.DataLoadAcc acc →
            (@Eq.{1} Bool pair Bool.true →
                Or (@Eq.{1} Nat n (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                  (@Eq.{1} Nat n
                    (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16))))) →
              IsaWitness.Std.Mem.Store.inQuantity16 va n →
                IsaWitness.Std.Mem.Store.MemPremises s →
                  (@Eq.{1} Bool ((acc.acqsc.or acc.acqpc).or acc.relsc) Bool.true →
                      @Eq.{1} Bool aligned Bool.true) →
                    (∀ (alt : IsaWitness.Std.Translate.Alt),
                        @Membership.mem.{0, 0} IsaWitness.Std.Translate.Alt
                            (List.{0} IsaWitness.Std.Translate.Alt)
                            (@List.instMembership.{0} IsaWitness.Std.Translate.Alt)
                            (IsaWitness.Std.Translate.translate c
                                (IsaWitness.Std.Translate.memOf s)
                                (IsaWitness.Std.Translate.accessOf acc aligned) va).alts
                            alt →
                          ∀ (pa : Nat) (attrs : IsaWitness.Std.Translate.Attrs) (ng gp : Bool),
                            @Eq.{1} IsaWitness.Std.Translate.Outcome alt.outcome
                                (IsaWitness.Std.Translate.Outcome.ok pa attrs ng gp) →
                              And
                                (∀ (i : Nat),
                                  @LT.lt.{0} Nat instLTNat i n →
                                    @Eq.{1} Bool
                                      (IsaWitness.Std.Translate.isMMIO
                                        (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                          (@instHAdd.{0} Nat instAddNat) pa i))
                                      Bool.false)
                                (And
                                  (@LE.le.{0} Nat instLENat
                                    (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                      (@instHAdd.{0} Nat instAddNat) pa n)
                                    (@HPow.hPow.{0, 0, 0} Nat Nat Nat
                                      (@instHPow.{0, 0} Nat Nat
                                        (@instPowNat.{0} Nat instNatPowNat))
                                      (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                                      (@OfNat.ofNat.{0} Nat (nat_lit 56)
                                        (instOfNatNat (nat_lit 56)))))
                                  (∀ (i : Nat),
                                    @LT.lt.{0} Nat instLTNat i n →
                                      @Eq.{1} Bool
                                        (@Option.isSome.{0}
                                          (BitVec
                                            (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                              (instOfNatNat (nat_lit 8))))
                                          (@Std.ExtHashMap.get?.{0, 0} Nat
                                            (BitVec
                                              (@OfNat.ofNat.{0} Nat (nat_lit 8)
                                                (instOfNatNat (nat_lit 8))))
                                            (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat)
                                            instHashableNat
                                            (@Std.instEquivBEqOfLawfulOrderBEqOfIsPreorder.{0} Nat
                                              (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat)
                                              instLENat Nat.instLawfulOrderBEq
                                              Lean.Grind.instIsPreorderNat)
                                            (@instLawfulHashableOfLawfulBEq.{0} Nat
                                              (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat)
                                              instHashableNat Nat.instLawfulBEq)
                                            (IsaWitness.Std.Translate.applyUpdate c.ee
                                              (@Sail.ConcurrencyInterfaceV1.SequentialState.mem
                                                ArmFull.Regs
                                                Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                                                ArmFull.instArch_armFull s)
                                              alt.update)
                                            (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat
                                              (@instHAdd.{0} Nat instAddNat) pa i)))
                                        Bool.true))) →
                      @Eq.{1}
                          (EStateM.Result.{0} (Sail.Error ArmFull.exception)
                            (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                              Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                              ArmFull.instArch_armFull)
                            (BitVec
                              (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n
                                (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))
                          (ArmFull.Functions.AArch64_MemSingle_read__1 va n acc aligned pair s)
                          (@EStateM.Result.ok.{0} (Sail.Error ArmFull.exception)
                            (@Sail.ConcurrencyInterfaceV1.SequentialState ArmFull.Regs
                              Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                              ArmFull.instArch_armFull)
                            (BitVec
                              (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) n
                                (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                            v t) →
                        IsaWitness.Std.Mem.Store.ReadPost s
                          (IsaWitness.Std.Translate.translate c (IsaWitness.Std.Translate.memOf s)
                            (IsaWitness.Std.Translate.accessOf acc aligned) va)
                          c.ee n v t :=
  @_root_.IsaWitness.Std.Leak.TypedMem.readPostOfSuccess

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.ReadSuccess
