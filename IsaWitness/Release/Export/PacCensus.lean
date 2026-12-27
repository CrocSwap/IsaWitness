/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Release.Export.PrewriteActual
public import IsaWitness.Release.Export.LiteralOrder
public import IsaWitness.Release.Export.PacCalls
import IsaWitness.ModelIface.Step.Export.UserPacEntry
import IsaWitness.ModelIface.Arch.Export.S3PacWpDet
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open IsaWitness.Release.Export.Faults (ErrorCallQ FaultOrder nonDirect)
open IsaWitness.Release.Export.Proof.Effects (ErrorCalls)
@[expose] public noncomputable section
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
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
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
open IsaWitness.Release.Export.SingleFaultOrder

private theorem dropInv {α : Type} {Is Iw E : State → Prop}
    {res : EStateM.Result (Sail.Error exception) State α}
    (h : RunOK2 Is Iw E res) : RunOK2 (fun _ => True) Iw E res := by
  cases res with
  | ok v t => trivial
  | error err t => cases err <;> exact h

theorem pacErrorCalls {W : Footprint} (ctx : GapCtx fullInventory W x)
    (dis : W.Pairwise Exception.Disj) (rc : Loc.field .RC ∈ W)
    (term : ∀ {α : Type}, Call α → Prop) : ErrorCalls @ErrorCallQ W [.pac] x @term := by
  intro α a u hk hi _
  cases a with
  | pac op =>
    have key := IsaWitness.Release.Export.Entry.pac_runOK2P ctx dis rc hi op
    exact ⟨fun _ => key, fun _ => dropInv key⟩
  | mem op => cases op <;> simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

def pacTable := formsLiteral ++ formsPacOrder.take 10

theorem pacKinds : ∀ f ∈ pacTable,
    ((fullInventory f).map fun w => w.effects.calls.all ((.pac :: memoryKinds).contains ·)) =
      some true := by decide +kernel

theorem pacCalls (H : S3HypFullG fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (ks : ∀ k ∈ d.witness.effects.calls, k ∈ .pac :: memoryKinds) :
    ErrorCalls @ErrorCallQ (censusWritesFp d.witness)
      (nonDirect d.witness.effects.calls) x @PartTakenTerm := by
  have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  have fp := (facts.census_enc_v2 inv s c acc H _ _ d.inInv).1
  intro α a u hk
  have member := (List.mem_filter.mp hk).1
  rcases List.mem_cons.mp (ks _ member) with pac | mem
  · have rc := rc_mem_callWrites (pac ▸ member : CallKind.pac ∈ d.witness.effects.calls)
    exact pacErrorCalls (formGapCtx H reach form).1 fp.2.2.2.1
      (List.mem_insert_of_mem (List.mem_append_right _ rc)) _ a u (List.mem_singleton.mpr pac)
  exact memorySubsetCalls (ks := [a.kind]) H reach form (by simpa using member)
    (by simpa using mem) a u (by simp)

end IsaWitness.Release.Export.Faults
