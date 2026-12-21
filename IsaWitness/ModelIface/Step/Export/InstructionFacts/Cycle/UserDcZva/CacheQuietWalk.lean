/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Cycle.Interface.Vocab
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Interface.Observation
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.OrderedCutV3Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TraceBytes
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.DataVATraceV3
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.WalkEventV3
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Cycle.Internal.UserDcZva.CacheQuietWalk

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.CacheQuietWalk
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem cache_quiet_walk :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {x u : IsaWitness.Std.State}
      {va : BitVec (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))}
      {acc : ArmFull.AccessDescriptor} {c : IsaWitness.Std.Translate.Cfg},
      Or (@Eq.{1} ArmFull.AccessType acc.acctype ArmFull.AccessType.AccessType_DC)
          (@Eq.{1} ArmFull.AccessType acc.acctype ArmFull.AccessType.AccessType_IC) →
        IsaWitness.Std.Cycle.DataMemoryBacked x →
          @Eq.{1} (Option.{0} IsaWitness.Std.Translate.Cfg) (IsaWitness.Std.Translate.cfgAt x va)
              (@Option.some.{0} IsaWitness.Std.Translate.Cfg c) →
            IsaWitness.Std.Leak.EventsPrefix x u →
              (∀ (e : @Sail.ConcurrencyInterfaceV1.Event ArmFull.instArch_armFull),
                  @Membership.mem.{0, 0}
                      (@Sail.ConcurrencyInterfaceV1.Event ArmFull.instArch_armFull)
                      (List.{0} (@Sail.ConcurrencyInterfaceV1.Event ArmFull.instArch_armFull))
                      (@List.instMembership.{0}
                        (@Sail.ConcurrencyInterfaceV1.Event ArmFull.instArch_armFull))
                      (IsaWitness.Std.Leak.eventDelta x u) e →
                    IsaWitness.Std.Leak.WalkEventV3 e) →
                (∀ (pa len : Nat) (v : Option.{0} Nat)
                    (k :
                      Sail.ConcurrencyInterfaceV1.Access_kind
                        (@Sail.ConcurrencyInterfaceV1.Arch.arch_ak ArmFull.instArch_armFull))
                    (tag : Bool),
                    @Membership.mem.{0, 0}
                        (@Sail.ConcurrencyInterfaceV1.Event ArmFull.instArch_armFull)
                        (List.{0} (@Sail.ConcurrencyInterfaceV1.Event ArmFull.instArch_armFull))
                        (@List.instMembership.{0}
                          (@Sail.ConcurrencyInterfaceV1.Event ArmFull.instArch_armFull))
                        (IsaWitness.Std.Leak.eventDelta x u)
                        (@Sail.ConcurrencyInterfaceV1.Event.memRead ArmFull.instArch_armFull pa len
                          v k tag) →
                      @Membership.mem.{0, 0} Nat (List.{0} Nat) (@List.instMembership.{0} Nat)
                        (IsaWitness.Std.Translate.translate c (IsaWitness.Std.Translate.memOf x)
                            (IsaWitness.Std.Translate.accessOf acc Bool.true) va).reads
                        pa) →
                  And (IsaWitness.Std.Leak.EventsPrefix x u)
                    (And (IsaWitness.Std.Leak.NoSveData x u)
                      (@Eq.{1} (List.{0} (Prod.{0, 0} (Option.{0} Nat) (Prod.{0, 0} Nat Bool)))
                        (IsaWitness.Std.Leak.dataVATraceV3 (IsaWitness.Std.Leak.eventDelta x u))
                        (@List.nil.{0} (Prod.{0, 0} (Option.{0} Nat) (Prod.{0, 0} Nat Bool))))) :=
  @_root_.IsaWitness.Std.Leak.cache_quiet_walk

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.CacheQuietWalk
