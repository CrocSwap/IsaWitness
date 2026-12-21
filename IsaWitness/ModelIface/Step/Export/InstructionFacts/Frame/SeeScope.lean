/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.G_3
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0215
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Shims
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Frame.Internal.SeeScope

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Frame.SeeScope
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem bigEndian_See :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (s : IsaWitness.Std.State) (see : Int)
      (kind : ArmFull.AccessType),
      @Eq.{1} (Option.{0} Bool)
        (@IsaWitness.Std.Translate.runVal Bool (ArmFull.Functions.BigEndian kind)
          (@IsaWitness.Std.Kit.Closure.WKeep.W Int ArmFull.Register.SEE see s))
        (@IsaWitness.Std.Translate.runVal Bool (ArmFull.Functions.BigEndian kind) s) :=
  @_root_.IsaWitness.Std.UserView.SeeScope.bigEndian_See

theorem cfgAt_See :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (s : IsaWitness.Std.State) (see : Int)
      (va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))),
      @Eq.{1} (Option.{0} IsaWitness.Std.Translate.Cfg)
        (IsaWitness.Std.Translate.cfgAt
          (@IsaWitness.Std.Kit.Closure.WKeep.W Int ArmFull.Register.SEE see s) va)
        (IsaWitness.Std.Translate.cfgAt s va) :=
  @_root_.IsaWitness.Std.UserView.SeeScope.cfgAt_See

theorem inScope_See :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {s : IsaWitness.Std.State}
      {va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))}
      {acc : ArmFull.AccessDescriptor} {c : IsaWitness.Std.Translate.Cfg} (see : Int),
      IsaWitness.Std.Translate.InScope s va acc c →
        IsaWitness.Std.Translate.InScope
          (@IsaWitness.Std.Kit.Closure.WKeep.W Int ArmFull.Register.SEE see s) va acc c :=
  @_root_.IsaWitness.Std.UserView.SeeScope.inScope_See

theorem memPremises_See :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {s : IsaWitness.Std.State} (see : Int),
      IsaWitness.Std.Mem.Store.MemPremises s →
        IsaWitness.Std.Mem.Store.MemPremises
          (@IsaWitness.Std.Kit.Closure.WKeep.W Int ArmFull.Register.SEE see s) :=
  @_root_.IsaWitness.Std.UserView.SeeScope.memPremises_See

theorem off_See :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {s : IsaWitness.Std.State} (see : Int),
      IsaWitness.Std.Debug.Off s →
        IsaWitness.Std.Debug.Off
          (@IsaWitness.Std.Kit.Closure.WKeep.W Int ArmFull.Register.SEE see s) :=
  @_root_.IsaWitness.Std.UserView.SeeScope.off_See

theorem inScope_decodePrefix :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {s : IsaWitness.Std.State}
      {va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))}
      {acc : ArmFull.AccessDescriptor} {c : IsaWitness.Std.Translate.Cfg} (see : Int)
      (ks : List.{0} Nat),
      IsaWitness.Std.Translate.InScope s va acc c →
        IsaWitness.Std.Translate.InScope
          (IsaWitness.Std.BtiStep.bumpsState ks
            (@Sail.ConcurrencyInterfaceV1.SequentialState.mk ArmFull.Regs
              Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
              (@Sail.ConcurrencyInterfaceV1.RegisterRef.set ArmFull.Regs Int ArmFull.Register.SEE
                see
                (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s))
              (@Sail.ConcurrencyInterfaceV1.SequentialState.choiceState ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)
              (@Sail.ConcurrencyInterfaceV1.SequentialState.choiceOcc ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)
              (@Sail.ConcurrencyInterfaceV1.SequentialState.mem ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)
              (@Sail.ConcurrencyInterfaceV1.SequentialState.tags ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)
              (@Sail.ConcurrencyInterfaceV1.SequentialState.cycleCount ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)
              (@Sail.ConcurrencyInterfaceV1.SequentialState.sailOutput ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)
              (@Sail.ConcurrencyInterfaceV1.SequentialState.events ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)))
          va acc c :=
  @_root_.IsaWitness.Std.UserView.SeeScope.inScope_decodePrefix

theorem memPremises_decodePrefix :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {s : IsaWitness.Std.State} (see : Int)
      (ks : List.{0} Nat),
      @Eq.{1} (BitVec (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
          (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                s).PSTATE.EL
          (BitVec.ofNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
            (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) →
        IsaWitness.Std.Mem.Store.MemPremises s →
          IsaWitness.Std.Mem.Store.MemPremises
            (IsaWitness.Std.BtiStep.bumpsState ks
              (@Sail.ConcurrencyInterfaceV1.SequentialState.mk ArmFull.Regs
                Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull
                (@Sail.ConcurrencyInterfaceV1.RegisterRef.set ArmFull.Regs Int ArmFull.Register.SEE
                  see
                  (@Sail.ConcurrencyInterfaceV1.SequentialState.regs ArmFull.Regs
                    Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s))
                (@Sail.ConcurrencyInterfaceV1.SequentialState.choiceState ArmFull.Regs
                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)
                (@Sail.ConcurrencyInterfaceV1.SequentialState.choiceOcc ArmFull.Regs
                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)
                (@Sail.ConcurrencyInterfaceV1.SequentialState.mem ArmFull.Regs
                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)
                (@Sail.ConcurrencyInterfaceV1.SequentialState.tags ArmFull.Regs
                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)
                (@Sail.ConcurrencyInterfaceV1.SequentialState.cycleCount ArmFull.Regs
                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)
                (@Sail.ConcurrencyInterfaceV1.SequentialState.sailOutput ArmFull.Regs
                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s)
                (@Sail.ConcurrencyInterfaceV1.SequentialState.events ArmFull.Regs
                  Sail.ConcurrencyInterfaceV1.oracleChoiceSource ArmFull.instArch_armFull s))) :=
  @_root_.IsaWitness.Std.UserView.SeeScope.memPremises_decodePrefix

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Frame.SeeScope
