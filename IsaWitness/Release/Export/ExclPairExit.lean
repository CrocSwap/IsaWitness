/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Release.Export.BranchCensus
public import IsaWitness.Release.Export.ExclPairOrder
public import IsaWitness.Release.Export.BranchOrder
import IsaWitness.ModelIface.Step.Export.UserPacEntry
import IsaWitness.ModelIface.Arch.Export.S3PacWpDet
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open IsaWitness.Release.Export.Faults (ErrorCallQ)
open IsaWitness.Release.Export.Proof.Effects (ErrorCalls TakenRegs)
@[expose] public noncomputable section
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release
open IsaWitness.Release.Export.Assumptions
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User IsaWitness.Release.Export.Proof
open IsaWitness.Forms.Impl.Forms
namespace IsaWitness.Release.Export.Faults
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Cycle.Proof.User.Lanes
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
open IsaWitness.Release.Export.SystemCases IsaWitness.Release.Instruction.Lanes IsaWitness.Release.Export.Memory.Lanes
open IsaWitness.Release.Export.Profile

variable {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
open IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects IsaWitness.Cycle.Proof.User.Faults IsaWitness.Release.Export.Proof.Faults
open IsaWitness.Release.Export.FaultOrderProfile
open IsaWitness.Forms LoadStore.Exclusive
def CheckedPair (fs : List Form) : Prop :=
  ∀ g ∈ fs, ∀ w : FormWitness g, fullInventory g = some w →
    ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, PairOrder (cs.prog real x)

private theorem pairCons {f : Form} (d : FormData f) {fs : List Form}
    (eq : fullInstance.data f = some d)
    (hOrd : ∀ cs ∈ d.cases, ∀ (real : Type) [SailReal real] x, PairOrder (cs.prog real x))
    (rest : CheckedPair fs) : CheckedPair (f :: fs) := by
  intro g hg w hw
  rcases List.mem_cons.mp hg with rfl | tail
  · unfold fullInventory IsaWitness.Forms.Api.Instance.inventory at hw
    split at hw
    · rename_i d' hd
      cases Option.some.inj (hd.symm.trans eq)
      cases hw
      exact hOrd
    contradiction
  exact rest g tail w hw

open PairOrder

theorem checkedPair : CheckedPair formsExclPair := by
  refine pairCons LDXP.data rfl ?_ <| pairCons LDAXP.data rfl ?_ <| fun _ h => nomatch h
  · refine IsaWitness.Release.Export.Faults.BranchOrder.eodCases LDXP.prog LDXP.form.seeIndex [] ?_
    exact fun b _ => IsaWitness.Release.Export.Faults.PairOrder.decode b _ _ _ _ _
  · refine IsaWitness.Release.Export.Faults.BranchOrder.eodCases LDAXP.prog LDAXP.form.seeIndex [] ?_
    exact fun b _ => IsaWitness.Release.Export.Faults.PairOrder.decode b _ _ _ _ _

theorem exclPairKinds : ∀ g ∈ formsExclPair,
    ((fullInventory g).map fun w => w.effects.calls.all
      ((CallKind.defect .ldxpOverlap128 :: memoryKinds).contains ·)) = some true := by
  decide +kernel

theorem pairCalls (H : S3HypFullG fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ formsExclPair) : ErrorCalls @ErrorCallQ (censusWritesFp d.witness)
      d.witness.effects.calls x @PartTakenTerm := by
  have ks := exclPairKinds _ h
  rw [H.invCanon _ _ d.inInv] at ks
  simp only [Option.map_some, Option.some.injEq, List.all_eq_true, List.contains_iff_mem] at ks
  intro α a u hk
  rcases List.mem_cons.mp (ks _ hk) with defect | mem
  · intro hi hq
    cases a with
    | mem op => cases op <;> contradiction
    | sys op => cases op <;> contradiction
    | userSys op => cases op <;> contradiction
    | exc op => cases op <;> contradiction
    | defect op => exact (hq.scope : False).elim
    | _ => contradiction
  exact memorySubsetCalls (ks := [a.kind]) H reach form (by simpa using hk)
    (by simpa using mem) a u (by simp)

end IsaWitness.Release.Export.Faults
