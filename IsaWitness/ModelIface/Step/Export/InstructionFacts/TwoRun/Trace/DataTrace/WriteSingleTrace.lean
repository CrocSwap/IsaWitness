/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.G_2
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0048
public import ArmFull.Fn.M0882
public import ArmFull.Fn.M1094
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Interface.Observation
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.CycleExplicitV2.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TraceBytes
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TypedMemDefs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.DataVATraceV3
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.WriteSingleTrace

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.WriteSingleTrace
set_option autoImplicit false

theorem singleWriteTrace :
    ∀ [IsaWitness.ModelIface.Step.StepFacts],
      (∀ (va : BitVec (64 : Nat)) (acc : ArmFull.AccessDescriptor) (al : Bool) (k : Int)
          {s t : IsaWitness.Std.State} {ad : ArmFull.AddressDescriptor},
          Eq.{1} (ArmFull.Functions.AArch64_TranslateAddress va acc al k s)
              (EStateM.Result.ok.{0} ad t) →
            And (Eq.{1} t.regs.FeatureImpl s.regs.FeatureImpl)
              (Eq.{1} (ArmFull.Register.SPESampleInFlight.get t.regs)
                (ArmFull.Register.SPESampleInFlight.get s.regs))) →
        ∀
          (trace :
            List.{0} Sail.ConcurrencyInterfaceV1.Event →
              List.{0} (Prod.{0, 0} (Option.{0} Nat) (Prod.{0, 0} Nat Bool))),
          Or (Eq.{1} trace IsaWitness.Std.Leak.dataVATraceV2)
              (Eq.{1} trace IsaWitness.Std.Leak.dataVATraceV3) →
            (∀ (xs ys : List.{0} Sail.ConcurrencyInterfaceV1.Event),
                Eq.{1} (trace (HAppend.hAppend.{0, 0, 0} xs ys))
                  (HAppend.hAppend.{0, 0, 0} (trace xs) (trace ys))) →
              ∀ (va : BitVec (64 : Nat)) (size : Nat) (acc : ArmFull.AccessDescriptor)
                (aligned ispair : Bool) (s t : IsaWitness.Std.State)
                (v : BitVec (HMul.hMul.{0, 0, 0} size (8 : Nat))),
                IsaWitness.Std.Leak.TypedMem.Access va size acc Bool.true →
                  Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_MTE2) Bool.false →
                    Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_TME) Bool.false →
                      Eq.{1} (ArmFull.Register.SPESampleInFlight.get s.regs) Bool.false →
                        (∀ (u m : IsaWitness.Std.State) (ad : ArmFull.AddressDescriptor),
                            Eq.{1} u.regs s.regs →
                              Eq.{1} u.mem s.mem →
                                Eq.{1}
                                    (ArmFull.Functions.AArch64_TranslateAddress va acc aligned
                                      (Nat.cast.{0} size) u)
                                    (EStateM.Result.ok.{0} ad m) →
                                  Eq.{1} (ArmFull.Functions.IsFault ad) Bool.false →
                                    And (IsaWitness.Std.Leak.EventsPrefix u m)
                                      (And
                                        (Eq.{1} (trace (IsaWitness.Std.Leak.eventDelta u m))
                                          List.nil.{0})
                                        (And (IsaWitness.Std.Leak.NormalWB ad.memattrs)
                                          (Eq.{1}
                                            (IsaWitness.Std.Translate.isMMIO
                                              ad.paddress.address.toNat)
                                            Bool.false)))) →
                          Eq.{1}
                              (ArmFull.Functions.AArch64_MemSingle_set__1 va size acc aligned
                                ispair v s)
                              (EStateM.Result.ok.{0} Unit.unit t) →
                            And (IsaWitness.Std.Leak.EventsPrefix s t)
                              (Eq.{1} (trace (IsaWitness.Std.Leak.eventDelta s t))
                                (List.cons.{0}
                                  (Prod.mk.{0, 0} (Option.some.{0} va.toNat)
                                    (Prod.mk.{0, 0} size Bool.true))
                                  List.nil.{0})) :=
  @_root_.IsaWitness.Std.Leak.TypedMem.singleWriteTrace

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.WriteSingleTrace
