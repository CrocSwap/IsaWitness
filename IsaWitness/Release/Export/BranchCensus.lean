/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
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

open IsaWitness.Release.Export.Faults (ErrorCallQ FaultArg)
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
open IsaWitness.Std.Forms.Branch

theorem branchFaultArg {p : Prog} (h : ∀ G, p.CallArgs @FaultArg G) (G : Regs → Prop) :
    (IsaWitness.Forms.Impl.EodCases.bteCall p).CallArgs @FaultArg G :=
  ⟨fun _ _ => trivial, fun _ => h _⟩

theorem branchFaultArg_actual {g : Form} {wit : FormWitness g}
    (h : g ∈ formsBranch) (canon : fullInventory g = some wit) :
    ∀ cs ∈ wit.spec.cases, ∀ (real : Type) [SailReal real] v G,
      (cs.prog real v).CallArgs @FaultArg G ∧
      (IsaWitness.Forms.Impl.EodCases.bteCall (cs.prog real v)).CallArgs @FaultArg G := by
  have all : ∀ op ∈ formsBranch,
      ((fullInventory op).map fun w => w.effects.calls.contains .takeException) =
        some false := by decide +kernel
  have no := all _ h
  rw [canon] at no
  have ne : CallKind.takeException ∉ wit.effects.calls := by simpa using no
  intro cs hc real _ v G
  have ok := callArgs_faultArg_of_noTake ne (wit.effects.calls_ok cs hc real v)
  exact ⟨ok G, branchFaultArg ok G⟩

theorem gcsCalls {W : Footprint} (term : ∀ {α : Type}, Call α → Prop) :
    ErrorCalls @ErrorCallQ W [.gcsPush, .gcsPop] x @term := by
  intro α a u hk hi hq
  have off : featureAt u.regs .FEAT_GCS = false := hi.1.1.1.2.1.1.1.2.2.2.2.2.2.2.1
  have disabled : gcsPushAt u.regs = false := by
    simp only [gcsPushAt, gcsSelected, off, Bool.false_and]
  cases a with
  | mem op =>
    cases op with
    | gcsPush v | gcsPop v _ =>
      have on : gcsPushAt u.regs = true := hq.scope
      exact absurd (disabled.symm.trans on) (by decide)
    | _ => simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

theorem branchKinds : ∀ g ∈ formsBranch,
    ((fullInventory g).map fun w => w.effects.calls.all
      (([CallKind.gcsPush, .gcsPop] ++ (CallKind.pac :: memoryKinds)).contains ·)) =
      some true := by decide +kernel

theorem branchCalls (H : S3HypFullG fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ formsBranch) : ErrorCalls @ErrorCallQ (censusWritesFp d.witness)
      d.witness.effects.calls x @PartTakenTerm := by
  have ks := branchKinds _ h
  rw [H.invCanon _ _ d.inInv] at ks
  simp only [Option.map_some, Option.some.injEq, List.all_eq_true, List.contains_iff_mem] at ks
  intro α a u hk
  rcases List.mem_append.mp (ks _ hk) with gcs | rest
  · exact gcsCalls _ a u gcs
  rcases List.mem_cons.mp rest with pac | mem
  · have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
    have fp := (facts.census_enc_v2 inv s c acc H _ _ d.inInv).1
    have rc := rc_mem_callWrites (pac ▸ hk : CallKind.pac ∈ d.witness.effects.calls)
    exact pacErrorCalls (formGapCtx H reach form).1 fp.2.2.2.1
      (List.mem_insert_of_mem (List.mem_append_right _ rc)) _ a u (List.mem_singleton.mpr pac)
  exact memorySubsetCalls (ks := [a.kind]) H reach form (by simpa using hk)
    (by simpa using mem) a u (by simp)

end IsaWitness.Release.Export.Faults
