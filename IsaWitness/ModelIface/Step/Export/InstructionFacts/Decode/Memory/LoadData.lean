/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.DefsP.T1
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Decode.Memory.LoadDataDefs
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadData

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.LoadData
set_option autoImplicit false

theorem dataTranslation_cases :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (c : IsaWitness.Std.Translate.Cfg)
      (mem : IsaWitness.Std.Translate.PhysMem) (acc : IsaWitness.Std.Translate.Access)
      (va : BitVec (64 : Nat)),
      Eq.{1} acc.fetch Bool.false →
        Or
          (Exists.{1} fun (alt : IsaWitness.Std.Translate.Alt) =>
            Exists.{1} fun (pa : Nat) =>
              Exists.{1} fun (attrs : IsaWitness.Std.Translate.Attrs) =>
                Exists.{1} fun (ng : Bool) =>
                  Exists.{1} fun (gp : Bool) =>
                    And
                      (Eq.{1} (IsaWitness.Std.Translate.translate c mem acc va).alts
                        (List.cons.{0} alt List.nil.{0}))
                      (Eq.{1} alt.outcome (IsaWitness.Std.Translate.Outcome.ok pa attrs ng gp)))
          (∀ (alt : IsaWitness.Std.Translate.Alt),
            Membership.mem.{0, 0} (IsaWitness.Std.Translate.translate c mem acc va).alts alt →
              Exists.{1} fun (kind : IsaWitness.Std.Translate.FaultKind) =>
                Exists.{1} fun (level : Nat) =>
                  Eq.{1} alt.outcome (IsaWitness.Std.Translate.Outcome.fault kind level)) :=
  @_root_.IsaWitness.Std.Translate.Proof.dataTranslation_cases

theorem readAlignmentGuard_of_unordered :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {s : IsaWitness.Std.State} {va : BitVec (64 : Nat)}
      {n : Nat} {acc : ArmFull.AccessDescriptor} {c : IsaWitness.Std.Translate.Cfg},
      IsaWitness.Std.Translate.InScope s va acc c →
        IsaWitness.Std.Mem.Store.DataLoadAcc acc →
          IsaWitness.Std.Mem.Store.MemPremises s →
            Eq.{1} ((acc.acqsc.or acc.acqpc).or acc.relsc) Bool.false →
              IsaWitness.Std.Translate.Proof.ReadAlignmentGuard s va n acc :=
  @_root_.IsaWitness.Std.Translate.Proof.readAlignmentGuard_of_unordered

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.LoadData
