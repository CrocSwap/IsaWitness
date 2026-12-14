/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6PairCalls
public import IsaWitness.Release.Export.L6ProfileCalls
public import IsaWitness.Release.Export.L6ReadCalls
public import IsaWitness.Release.Export.L6WriteCalls
public import IsaWitness.Release.Export.L6Monitor
public import IsaWitness.Release.Export.L6FaultOrderProfile
public import IsaWitness.Release.Export.L6CheckedProfileFamilies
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
open IsaWitness.Cycle.Proof.L6.L2 IsaWitness.Cycle.Proof.L6.L5B
open IsaWitness.Release.Export.L6Profile
open IsaWitness.Release.Export.L6FaultOrderProfile

def memoryKinds : List CallKind :=
  [.read, .readP, .write, .writeP, .setExclusive, .profile] ++ simpleKinds

def orderedExclusive := formsOrdered ++ formsExclusive.take 6

theorem orderedKinds : ∀ f ∈ orderedExclusive,
    ((fullInventory f).map fun w => w.effects.calls.all (memoryKinds.contains ·)) = some true := by
  decide +kernel

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s f x r : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

omit [SailReal.Laws real] in
theorem memorySubsetCalls {ks : List CallKind} (H : S3HypFullG fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (_form : ExecForm real inv w x r d cs)
    (sub : ∀ k ∈ ks, k ∈ d.witness.effects.calls)
    (kinds : ∀ k ∈ ks, k ∈ memoryKinds) :
    ErrorCalls @ErrorCallQ (censusWritesFp d.witness)
      ks x @PartTakenTerm := by
  have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  have back := (facts.reachExec_execInv H reach).2.1
  have mem := facts.memPremises_reachExec H reach H.memCfg
  have fp := (facts.census_enc_v2 inv s c acc H _ _ d.inInv).1
  intro α a u hk
  have member := sub _ hk
  have h := kinds _ hk
  simp only [memoryKinds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (hr | hp | hw | hwp | he | hprof) | simple
  · exact L6ReadCalls.readErrorCalls back mem _ a u (List.mem_singleton.mpr hr)
  · exact L6ReadCalls.readPairErrorCalls back mem _ a u (List.mem_singleton.mpr hp)
  · exact L6WriteCalls.writeErrorCalls back mem _ a u (List.mem_singleton.mpr hw)
  · exact L6PairCalls.writePairErrorCalls back mem _ a u (List.mem_singleton.mpr hwp)
  · exact L6Monitor.monitorErrorCalls_of_census _ fp back mem (he ▸ member) a u (by simp [he])
  · exact profileErrorCalls_of_census _ fp (hprof ▸ member) a u (List.mem_singleton.mpr hprof)
  exact L6Primitive.simpleCalls _ _ a u simple

omit [SailReal.Laws real] in
theorem nonDirectMemoryCalls (H : S3HypFullG fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (_form : ExecForm real inv w x r d cs)
    (kinds : ∀ k ∈ nonDirect d.witness.effects.calls, k ∈ memoryKinds) :
    ErrorCalls @ErrorCallQ (censusWritesFp d.witness)
      (nonDirect d.witness.effects.calls) x @PartTakenTerm := by
  exact memorySubsetCalls H reach _form (fun _ hk => (List.mem_filter.mp hk).1) kinds

omit [SailReal.Laws real] in
theorem memoryCalls (H : S3HypFullG fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (_form : ExecForm real inv w x r d cs)
    (kinds : ∀ k ∈ d.witness.effects.calls, k ∈ memoryKinds) :
    ErrorCalls @ErrorCallQ (censusWritesFp d.witness)
      (nonDirect d.witness.effects.calls) x @PartTakenTerm :=
  nonDirectMemoryCalls H reach _form (fun k hk => kinds k (List.mem_filter.mp hk).1)

theorem orderedExit (H : S3HypFullG fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (args : (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True))
    (h : d.form ∈ orderedExclusive) : L5C.ExactFormExit (cs.prog real d.fields) x r := by
  have canon := H.invCanon _ _ d.inInv
  have ks := orderedKinds _ h
  rw [canon] at ks
  simp only [Option.map_some, Option.some.injEq, List.all_eq_true, List.contains_iff_mem] at ks
  have sub : d.form ∈ formsProfileFamilies := by
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_right _ h
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_take h))
  have checked := faultOrder_of_checkedProfile checkedProfileFamilies _ sub _ canon
  obtain ⟨quiet, arg⟩ := checked.2.2 cs form.1 real d.fields
  exact exit_of_faultCase H directEntry reach form args (.inr
    ⟨(formGapCtx H reach form).2, arg _, quiet, memoryCalls H reach form ks⟩)

end IsaWitness.Release.Export.L6Faults
