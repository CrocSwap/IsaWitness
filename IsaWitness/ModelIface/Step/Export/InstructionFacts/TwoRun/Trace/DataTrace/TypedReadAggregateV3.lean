/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0009
public import ArmFull.Fn.M0196
public import ArmFull.Fn.M1137
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.Cycle.Interface.UserMemFetch
public import IsaWitness.Cycle.Interface.Vocab
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Interface.S3Straddle
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.ByteRanges.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.ReadContract.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TypedBytesDefsV3
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TypedMemDefs
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedReadAggregateV3

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.TypedReadAggregateV3
set_option autoImplicit false

theorem read2_bytesV3 :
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
                      Eq.{1} acc.el ArmFull.Functions.EL0 →
                        IsaWitness.Std.Leak.Rel2.isReleaseAccType acc →
                          IsaWitness.Std.Mem.Store.DataLoadAcc acc →
                            ∀ (va : BitVec (64 : Nat)) (size : Nat) (ispair : Bool),
                              IsaWitness.Std.Leak.SizeOK size →
                                (Eq.{1} ispair Bool.true →
                                    Or (Eq.{1} size (8 : Nat)) (Eq.{1} size (16 : Nat))) →
                                  (Eq.{1} ((acc.acqsc.or acc.acqpc).or acc.relsc) Bool.true →
                                      Eq.{1} (IsaWitness.Std.Mem.Store.isAligned va size)
                                        Bool.true) →
                                    IsaWitness.Std.Leak.TypedMem.BytesV3 W sX
                                      (IsaWitness.Std.Leak.VaRange Bool.false va size)
                                      (ArmFull.Functions.Mem_read__2 va size acc ispair Bool.false) :=
  @_root_.IsaWitness.Std.Leak.TypedMem.ReadContract.read2_bytesV3

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.TypedReadAggregateV3
