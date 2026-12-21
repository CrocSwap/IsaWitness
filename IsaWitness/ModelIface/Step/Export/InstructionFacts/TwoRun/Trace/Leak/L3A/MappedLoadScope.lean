/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.MappedLoadScope.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.MappedStore.Defs
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedLoadScope

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedLoadScope
set_option autoImplicit false

theorem loadScope :
    IsaWitness.Std.Translate.InScope IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start
      (BitVec.ofNat (64 : Nat) (0 : Nat)) IsaWitness.ModelIface.Step.Leak.L3A.Mapped.loadAcc
      IsaWitness.ModelIface.Step.Leak.L3A.Mapped.config :=
  @_root_.IsaWitness.ModelIface.Step.Leak.L3A.Mapped.loadScope

theorem load_leaf :
    ∀ {alt : IsaWitness.Std.Translate.Alt},
      Membership.mem.{0, 0}
          (IsaWitness.Std.Translate.translate IsaWitness.ModelIface.Step.Leak.L3A.Mapped.config
              (IsaWitness.Std.Translate.memOf IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start)
              (IsaWitness.Std.Translate.accessOf IsaWitness.ModelIface.Step.Leak.L3A.Mapped.loadAcc
                Bool.true)
              (BitVec.ofNat (64 : Nat) (0 : Nat))).alts
          alt →
        And
          (Exists.{1} fun (a : IsaWitness.Std.Translate.Attrs) =>
            Exists.{1} fun (g : Bool) =>
              Exists.{1} fun (p : Bool) =>
                Eq.{1} alt.outcome (IsaWitness.Std.Translate.Outcome.ok (131072 : Nat) a g p))
          (Eq.{1} alt.update Option.none.{0}) :=
  @_root_.IsaWitness.ModelIface.Step.Leak.L3A.Mapped.load_leaf

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedLoadScope
