/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.L6.L5A.PrefixControl
import IsaWitness.ModelIface.Arch.Export.L6EntryVlow
import IsaWitness.ModelIface.Step.Export.L6Svc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.L6EntryFlags
import IsaWitness.ModelIface.Step.Export.L6Bti
import IsaWitness.ModelIface.Step.Export.L6SyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.L6Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.L6
open IsaWitness.Release.Export.L6Faults
namespace IsaWitness.Release.L6.L5A
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Cycle.Proof.L6.L5A IsaWitness.Cycle.Proof.L6.L2
open IsaWitness.Cycle.Proof.L6.L5B
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Forms.Impl.SimdControlFacts

open IsaWitness.Forms
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.LdstKit
namespace Prefix
variable {ts : List (Fin 32)}

theorem decode {p : Prog} (see : Int) (ks : List Nat) (h : Prefix ts p) :
    Prefix ts (Impl.BtiStep.decodePrefix see ks p) := by
  intro W x back mem hd calls sets frames safe G args s hg hi e u err
  cases sets with | setRegs sub sk =>
    cases frames with | setRegs fr fk =>
      rw [Impl.BtiStep.decodePrefix, run_setRegs_l2] at err
      apply Or.imp_right (Traced.lift ReadPath.write)
      exact (closed ts).bumps ks h back mem hd calls sk fk safe _ args _
        ⟨s,hg,rfl⟩ (set_census hd _ _ sub (by decide +kernel) fr s hi) e u err

theorem bti {F : Type} (E : Impl.BtiStep.ExecSpec F) (see : Int) (ks : List Nat)
    (enc : F → BitVec 32) (h : ∀ x, Prefix (structureTargets (enc x)) (E.prog x)) :
    ∀ cs ∈ Impl.BtiStep.cases E see ks, ∀ (real : Type) [SailReal real] x,
      Prefix (structureTargets (enc x)) (cs.prog real x) := by
  intro cs hc real _ x
  simp only [Impl.BtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact decode see ks (h x)
  · apply decode
    apply (closed _).test
    · apply call
      · intro s; simp [Call.kind, Exc.kind, simpleKinds]
      · exact fun _ h => h
      · exact fun _ => trivial
      · exact fun _ => h x
    · exact h x

def Checked {f : Form} (d : FormData f) : Prop :=
  ∀ cs ∈ d.cases, ∀ (real : Type) [SailReal real] x,
    Prefix (structureTargets (d.encode x)) (cs.prog real x)

def CheckedForm (f : Form) : Prop :=
  ∀ w : FormWitness f, fullInventory f = some w →
    ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x,
      Prefix (structureTargets (w.spec.encode x)) (cs.prog real x)

theorem ofData {f : Form} (d : FormData f) (eq : fullInstance.data f = some d)
    (h : Checked d) : CheckedForm f := by
  intro w hw
  unfold fullInventory IsaWitness.Forms.Api.Instance.inventory at hw
  split at hw
  · rename_i d' hd
    cases Option.some.inj (hd.symm.trans eq)
    cases Option.some.inj hw
    exact h
  · contradiction

end Prefix
end IsaWitness.Release.L6.L5A
