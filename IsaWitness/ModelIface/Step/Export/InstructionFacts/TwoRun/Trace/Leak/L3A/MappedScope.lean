/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0215
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.MappedStore.Defs
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedScope

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedScope
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem little :
    @Eq.{1} (Option.{0} Bool)
      (@IsaWitness.Std.Translate.runVal Bool
        (ArmFull.Functions.BigEndian IsaWitness.ModelIface.Step.Leak.L3A.Mapped.storeAcc.acctype)
        IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start)
      (@Option.some.{0} Bool Bool.false) :=
  @_root_.IsaWitness.ModelIface.Step.Leak.L3A.Mapped.little

theorem memory :
    IsaWitness.Std.Mem.Store.MemPremises IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start :=
  @_root_.IsaWitness.ModelIface.Step.Leak.L3A.Mapped.memory

theorem store_scope :
    IsaWitness.Std.Translate.InScope IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start
      (BitVec.ofNat (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
        (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
      IsaWitness.ModelIface.Step.Leak.L3A.Mapped.storeAcc
      IsaWitness.ModelIface.Step.Leak.L3A.Mapped.config :=
  @_root_.IsaWitness.ModelIface.Step.Leak.L3A.Mapped.store_scope

theorem store_ok :
    ∀ {alt : IsaWitness.Std.Translate.Alt},
      @Membership.mem.{0, 0} IsaWitness.Std.Translate.Alt (List.{0} IsaWitness.Std.Translate.Alt)
          (@List.instMembership.{0} IsaWitness.Std.Translate.Alt)
          (IsaWitness.Std.Translate.translate IsaWitness.ModelIface.Step.Leak.L3A.Mapped.config
              (IsaWitness.Std.Translate.memOf IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start)
              (IsaWitness.Std.Translate.accessOf
                IsaWitness.ModelIface.Step.Leak.L3A.Mapped.storeAcc Bool.true)
              (BitVec.ofNat (@OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64)))
                (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))).alts
          alt →
        And
          (@Exists.{1} IsaWitness.Std.Translate.Attrs fun (a : IsaWitness.Std.Translate.Attrs) =>
            @Exists.{1} Bool fun (g : Bool) =>
              @Exists.{1} Bool fun (p : Bool) =>
                @Eq.{1} IsaWitness.Std.Translate.Outcome alt.outcome
                  (IsaWitness.Std.Translate.Outcome.ok
                    (@OfNat.ofNat.{0} Nat (nat_lit 131072) (instOfNatNat (nat_lit 131072))) a g p))
          (@Eq.{1} (Option.{0} IsaWitness.Std.Translate.LeafUpdate) alt.update
            (@Option.none.{0} IsaWitness.Std.Translate.LeafUpdate)) :=
  @_root_.IsaWitness.ModelIface.Step.Leak.L3A.Mapped.store_ok

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedScope
