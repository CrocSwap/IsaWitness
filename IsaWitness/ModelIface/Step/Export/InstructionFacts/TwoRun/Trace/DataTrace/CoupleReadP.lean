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
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.Cycle.Interface.UserMemFetch
public import IsaWitness.Cycle.Interface.Vocab
public import IsaWitness.ModelIface.Arch.Interface.S3Straddle
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.ProjStep.Defs
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.CutCoupled
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.FlatDefs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.OrderedCutCall.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.ReadContract.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.Flat.FlatLE.Defs
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.CoupleReadP

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.CoupleReadP
set_option autoImplicit false

theorem coupleReadP :
    ∀ [inst : IsaWitness.ModelIface.Step.StepFacts] [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
      {D : IsaWitness.Std.State → Prop},
      IsaWitness.Std.Leak.TypedMem.ReadContract D →
        ∀ {W : IsaWitness.Std.Footprint} {sX : IsaWitness.Std.State}
          {acc : ArmFull.AccessDescriptor},
          IsaWitness.Std.Cycle.Proof.WriteFpOK W →
            Eq.{1} sX.regs.PSTATE.nRW (BitVec.ofNat (1 : Nat) (0 : Nat)) →
              IsaWitness.Std.Cycle.DataMemoryBacked sX →
                IsaWitness.Std.Mem.Store.MemPremises sX →
                  Eq.{1}
                      (IsaWitness.Std.Translate.runVal
                        (ArmFull.Functions.TranslationRegime ArmFull.Functions.EL0) sX)
                      (Option.some.{0} ArmFull.Regime.Regime_EL20) →
                    IsaWitness.Std.Leak.WBMap sX →
                      ∀ {H : IsaWitness.Std.UserView.Handler} {s t f g : IsaWitness.Std.State}
                        {va : BitVec (64 : Nat)} {n : Nat} {pair : Bool}
                        {v u : BitVec (HMul.hMul.{0, 0, 0} n (8 : Nat))}
                        {op :
                          IsaWitness.Std.State →
                            IsaWitness.Std.Call (BitVec (HMul.hMul.{0, 0, 0} n (8 : Nat)))}
                        {k : BitVec (HMul.hMul.{0, 0, 0} n (8 : Nat)) → IsaWitness.Std.Prog}
                        {bytes : Nat → BitVec (8 : Nat)},
                        Eq.{2} (op s)
                            (IsaWitness.Std.Call.mem
                              (IsaWitness.Std.Mem.Call.readP va n acc pair)) →
                          Eq.{2} (op f)
                              (IsaWitness.Std.Call.mem
                                (IsaWitness.Std.Mem.Call.readP va n acc pair)) →
                            IsaWitness.Std.Leak.ReadReady s va acc n pair →
                              D sX →
                                IsaWitness.Std.Cycle.Proof.ExecInvW W sX s →
                                  Eq.{1} ((op s).run s) (EStateM.Result.ok.{0} v t) →
                                    Eq.{1} (H (op f) f) (EStateM.Result.ok.{0} u g) →
                                      Eq.{1} u.toNat
                                          (IsaWitness.Std.Leak.FlatLE.leVal bytes va.toNat n) →
                                        (∀ (i : Nat),
                                            LT.lt.{0} i n →
                                              Eq.{1}
                                                (IsaWitness.Std.Translate.el0ReadByte? s
                                                  (HAdd.hAdd.{0, 0, 0} va
                                                    (BitVec.ofNat (64 : Nat) i)))
                                                (Option.some.{0}
                                                  (bytes (HAdd.hAdd.{0, 0, 0} va.toNat i)))) →
                                          (IsaWitness.Std.Cycle.Proof.ExecInvW W sX t →
                                              D t →
                                                IsaWitness.Std.Leak.CutCoupled
                                                  (fun {α : Type} => H)
                                                  (fun {α : Type} =>
                                                    IsaWitness.Std.Leak.plainAccsR)
                                                  (fun {α : Type} =>
                                                    IsaWitness.Std.Leak.plainWritesR)
                                                  (k v) t g) →
                                            IsaWitness.Std.Leak.CutCoupled (fun {α : Type} => H)
                                              (fun {α : Type} => IsaWitness.Std.Leak.plainAccsR)
                                              (fun {α : Type} => IsaWitness.Std.Leak.plainWritesR)
                                              (IsaWitness.Std.Prog.call op k) s f :=
  @_root_.IsaWitness.Std.Leak.TypedMem.ReadContract.coupleReadP

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.CoupleReadP
