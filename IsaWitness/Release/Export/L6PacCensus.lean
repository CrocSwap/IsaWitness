/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6PrewriteActual
public import IsaWitness.Release.Export.L6LiteralOrder
public import IsaWitness.Release.Export.L6PacCalls
import IsaWitness.ModelIface.Step.Export.L6PacEntry
import IsaWitness.ModelIface.Arch.Export.S3PacWpDet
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
open IsaWitness.Forms.Impl.Forms
namespace IsaWitness.Release.Export.L6Faults
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Cycle.Proof.L6.L5A
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
open IsaWitness.Release.Export.L6SystemCases IsaWitness.Release.L6.L5A
open IsaWitness.Release.Export.L6Profile

variable {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
open IsaWitness.Cycle.Proof.L6.L2 IsaWitness.Cycle.Proof.L6.L5B
open IsaWitness.Release.Export.L6SingleFaultOrder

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
    have key := L6Entry.pac_runOK2P ctx dis rc hi op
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

theorem pacExit (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ pacTable) : L5C.ExactFormExit (cs.prog real d.fields) x r := by
  have H := l1CycleStart357S_toS3HypFullG start
  have canon := H.invCanon _ _ d.inInv
  have ks := pacKinds _ h
  rw [canon] at ks
  simp only [Option.map_some, Option.some.injEq, List.all_eq_true, List.contains_iff_mem] at ks
  have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  have safe := facts.drawsSafe_s3_free _ _ _ _ H _ _ d.inInv real cs form.1 d.fields
  have args := scope357 (real := real) start f x r dr w d cs reach form
  have ord : FaultOrder (cs.prog real d.fields) := by
    rcases List.mem_append.mp h with lit | pac
    · exact (checkedLiteral _ lit _ canon).2 cs form.1 real d.fields
    exact (checkedPac _ pac _ canon).2 cs form.1 real d.fields
  exact exit_of_faultCase H directEntry reach form args (.inr
    ⟨(formGapCtx H reach form).2, ord.2 _, ErrorOrder.quiet ord.1 safe, pacCalls H reach form ks⟩)

end IsaWitness.Release.Export.L6Faults
