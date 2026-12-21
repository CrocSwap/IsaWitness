/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0009
public import ArmFull.Fn.M0196
public import ArmFull.Fn.M1093
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.Cycle.Interface.UserMemFetch
public import IsaWitness.Cycle.Interface.Vocab
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.OrderedCutV3Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.ReadContract.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TraceBytes
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TypedMemDefs
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.SingleReadNoSve

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.SingleReadNoSve
set_option autoImplicit false

theorem read_noSve :
    ∀ {D : IsaWitness.Std.State → Prop},
      IsaWitness.Std.Leak.TypedMem.ReadContract D →
        ∀ {W : IsaWitness.Std.Footprint} {sX s t : IsaWitness.Std.State} {va : BitVec (64 : Nat)}
          {n : Nat} {acc : ArmFull.AccessDescriptor} {aligned pair : Bool}
          {v : BitVec (HMul.hMul.{0, 0, 0} n (8 : Nat))},
          IsaWitness.Std.Leak.TypedMem.Access va n acc Bool.false →
            IsaWitness.Std.Cycle.DataMemoryBacked sX →
              IsaWitness.Std.Mem.Store.MemPremises sX →
                Eq.{1}
                    (IsaWitness.Std.Translate.runVal
                      (ArmFull.Functions.TranslationRegime ArmFull.Functions.EL0) sX)
                    (Option.some.{0} ArmFull.Regime.Regime_EL20) →
                  IsaWitness.Std.Leak.WBMap sX →
                    IsaWitness.Std.Cycle.Proof.ExecInvW W sX s →
                      Eq.{1} (ArmFull.Functions.AArch64_MemSingle_read__1 va n acc aligned pair s)
                          (EStateM.Result.ok.{0} v t) →
                        And (IsaWitness.Std.Leak.EventsPrefix s t)
                          (And (IsaWitness.Std.Leak.NoSveData s t)
                            (Eq.{1} (IsaWitness.Std.Leak.runBytesV3 s t)
                              (IsaWitness.Std.Leak.runBytes s t))) :=
  @_root_.IsaWitness.Std.Leak.TypedMem.ReadContract.read_noSve

theorem noTme :
    ∀ {W : IsaWitness.Std.Footprint} {sX s : IsaWitness.Std.State},
      IsaWitness.Std.Cycle.Proof.ExecInvW W sX s →
        Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_TME) Bool.false :=
  @_root_.IsaWitness.Std.Leak.TypedMem.noTme

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.SingleReadNoSve
