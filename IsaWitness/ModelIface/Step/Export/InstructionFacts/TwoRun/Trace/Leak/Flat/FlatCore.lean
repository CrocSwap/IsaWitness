/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T1
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.StepExports
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Shims
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Flat.FlatCore

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.Flat.FlatCore
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem planByte_el0Read :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {s : IsaWitness.Std.State}
      {va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))} {n : Nat}
      {acc : ArmFull.AccessDescriptor} {C : IsaWitness.Std.Translate.Cfg}
      {plan : List.{0} (Prod.{0, 0} Nat (Option.{0} IsaWitness.Std.Translate.LeafUpdate))},
      @Eq.{1}
          (Option.{0}
            (List.{0} (Prod.{0, 0} Nat (Option.{0} IsaWitness.Std.Translate.LeafUpdate))))
          (IsaWitness.Std.Mem.Store.readPlan s va n)
          (@Option.some.{0}
            (List.{0} (Prod.{0, 0} Nat (Option.{0} IsaWitness.Std.Translate.LeafUpdate))) plan) →
        (∀ (i : Nat),
            @LT.lt.{0} Nat instLTNat i n →
              @Eq.{1} (Option.{0} IsaWitness.Std.Translate.Cfg)
                (IsaWitness.Std.Translate.cfgAt s
                  (@HAdd.hAdd.{0, 0, 0}
                    (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                    (@instHAdd.{0}
                      (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                      (@BitVec.instAdd
                        (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                    va
                    (BitVec.ofNat (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                      i)))
                (@Option.some.{0} IsaWitness.Std.Translate.Cfg C)) →
          @Eq.{1} Bool (IsaWitness.Std.Translate.accessOf acc Bool.true).fetch Bool.false →
            IsaWitness.Std.ArchExport.Mem.Store.PlanOk s va acc n plan →
              (∀ (i : Nat),
                  @LT.lt.{0} Nat instLTNat i n →
                    @Eq.{1} Bool
                      (@Option.isSome.{0}
                        (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                        (@Std.ExtHashMap.get?.{0, 0} Nat
                          (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                          (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat) instHashableNat
                          (@Std.instEquivBEqOfLawfulOrderBEqOfIsPreorder.{0} Nat
                            (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat) instLENat
                            Nat.instLawfulOrderBEq Lean.Grind.instIsPreorderNat)
                          (@instLawfulHashableOfLawfulBEq.{0} Nat
                            (@instBEqOfDecidableEq.{0} Nat instDecidableEqNat) instHashableNat
                            Nat.instLawfulBEq)
                          (IsaWitness.Std.Mem.Store.planUpd C.ee plan
                            (@Sail.ConcurrencyInterfaceV1.SequentialState.mem ArmFull.Regs
                              Sail.ConcurrencyInterfaceV1.oracleChoiceSource
                              ArmFull.instArch_armFull s)
                            (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) i
                              (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                          (@Prod.fst.{0, 0} Nat (Option.{0} IsaWitness.Std.Translate.LeafUpdate)
                            (@List.getD.{0}
                              (Prod.{0, 0} Nat (Option.{0} IsaWitness.Std.Translate.LeafUpdate))
                              plan i
                              (@Prod.mk.{0, 0} Nat (Option.{0} IsaWitness.Std.Translate.LeafUpdate)
                                (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
                                (@Option.none.{0} IsaWitness.Std.Translate.LeafUpdate))))))
                      Bool.true) →
                ∀ (i : Nat),
                  @LT.lt.{0} Nat instLTNat i n →
                    @Eq.{1}
                      (Option.{0}
                        (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))
                      (IsaWitness.Std.Translate.el0ReadByte? s
                        (@HAdd.hAdd.{0, 0, 0}
                          (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                          (@instHAdd.{0}
                            (BitVec
                              (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))))
                            (@BitVec.instAdd
                              (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))))
                          va
                          (BitVec.ofNat
                            (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))) i)))
                      (@Option.some.{0}
                        (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))
                        (IsaWitness.Std.ArchExport.Mem.Store.planByte C.ee plan
                          (@Sail.ConcurrencyInterfaceV1.SequentialState.mem ArmFull.Regs
                            Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                            s)
                          i)) :=
  @_root_.IsaWitness.Std.Leak.FlatCore.planByte_el0Read

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.Flat.FlatCore
