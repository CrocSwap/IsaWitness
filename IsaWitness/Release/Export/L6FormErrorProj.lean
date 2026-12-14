/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6L5CProjections
public import IsaWitness.Release.Export.L6FaultCases
public import IsaWitness.Release.Export.L6Retry
public import IsaWitness.Cycle.Export.L6SimdStructL5BP1
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.S3V2Wiring

/-! # L6 Lane L5C (`#208` `FormErrorProjection`): specialize `ErrorQuiet` via `ExecInvP` -/

@[expose] public noncomputable section
open IsaWitness.ModelIface.Model
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.L6
open IsaWitness.Cycle.Proof.L6.L2 IsaWitness.Cycle.Proof.L6.L5B
open IsaWitness.Cycle.Proof.L6.L5C
open IsaWitness.Release.Export.L6Faults
open IsaWitness.Release.Export.L6L5CProjections
open IsaWitness.Release.Export.L6Retry

namespace IsaWitness.Release.Export.L6FormErrorProj
set_option autoImplicit false
set_option maxHeartbeats 800000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

/-- A retry may have changed SEE. Restart the footprint at the actual form start, so it need not
include SEE merely to account for the preceding attempt. -/
theorem execInvP_of_form {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG fullInventory inv s c acc) {sF sX r : State}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (reach : ReachExec s sF sX drawn w) (form : ExecForm real inv w sX r d cs)
    (W : Footprint) : ExecInvP W r r := by
  have hF : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  have hi := (hF.reachExec_execInv H reach).1
  apply execInvP_start
  refine ⟨?_, IsaWitness.Std.Exception.restore_self _ _⟩
  rcases form.2.2 with ⟨_, rfl⟩ | ⟨d0, c0, e, cl, hc, ctx, he, hs, _⟩
  · exact hi
  · have hw := (hF.seeRetryInv_of_link H.invCanon
      (hF.drawsSafe_s3_free _ _ _ _ H) cl hc ctx he hs hi).1.1
    have ti : TakenInv r r :=
      ⟨rfl, fun _ hn => (hn rfl).elim,
        fun _ _ _ _ _ _ => ⟨fun _ _ _ => rfl, id, fun _ => rfl, .inr rfl⟩, fun _ ht => ht⟩
    exact ⟨⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, fun _ => rfl, ti⟩,
      fun k _ => LocAlg.copy_self k _⟩

/-- What a taken primitive must deliver for an observable exception. -/
def TakenRegs (r u : State) : Prop :=
  u.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady u ∧ projRegs u = projRegs r

/-- Per-form sufficient conditions. The initial invariant, safe draws and argument scope come
from the cycle and inventory. -/
def FormErrorFacts (r : State) (p : Prog) : Prop :=
  ∃ (W : Footprint) (ws : List Loc) (ks : List CallKind) (rs : List RaiseKind)
    (term : ∀ {α : Type}, Call α → Prop),
    W.Pairwise Exception.Disj ∧ (∀ l ∈ ws, l ∈ W) ∧ (∀ l ∈ ws, l ∈ s3DataLocs) ∧
    (∀ {α : Type} (a : Call α) u, a.kind ∈ ks → ExecInvP W r u → projRegs u = projRegs r →
      LandScopeQ357S u a → ¬ term a →
      RunOK2 (ExecInvP W r) (fun v => projRegs v = projRegs r) (TakenRegs r)
        ((a.run : SailM α) u)) ∧
    (∀ {α : Type} (a : Call α) u, a.kind ∈ ks → ExecInvP W r u → projRegs u = projRegs r →
      LandScopeQ357S u a → term a →
      RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r) (TakenRegs r)
        ((a.run : SailM α) u)) ∧
    (∀ e : exception, RaiseKind.of e ∈ rs → AllowedExc e ∧ IsExceptionTaken e = false) ∧
    IsaWitness.Cycle.Proof.L6.L2.Prog.ErrorQuiet
      (Exception.Iesb.entryReadLocs ++ errorOrderUserLocs) @term p ∧
    p.Writes ws ∧ p.Calls ks ∧ p.Raises rs ∧ p.FramesOK

/-- Specialize `ErrorQuiet` for form entry using the reachable initial execution invariant. -/
theorem otherFormRegs_of_facts {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG fullInventory inv s c acc)
    (facts : ∀ sF sX drawn w r (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s sF sX drawn w → ExecForm real inv w sX r d cs →
      FormErrorFacts r (cs.prog real d.fields)) : OtherFormRegs real inv s := by
  have hF : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  intro sF sX drawn w r d cs reach form args u
  obtain ⟨W, ws, ks, rs, term, hd, hw, hws, call, last, hr, quiet, hwrites, hcalls, hraises, hfr⟩ :=
    facts sF sX drawn w r d cs reach form
  have safe := hF.drawsSafe_s3_free _ _ _ _ H d.form d.witness d.inInv real cs form.1 d.fields
  have init := execInvP_of_form H reach form W
  have err := fun {e : exception} (he : (cs.prog real d.fields).run r = .error (.User e) u) =>
    error_projection (E := TakenRegs r) (Q := @LandScopeQ357S) (Term := @term)
      r W hd hw hws call last hr _ quiet hwrites hcalls hraises safe hfr args init he
  constructor
  · intro e he hk _
    have no : IsExceptionTaken e = false := by
      cases e <;> simp [IsUNDEFINED, IsUNPREDICTABLE, IsExceptionTaken] at hk ⊢
    simpa only [no, Bool.false_eq_true, ite_false] using err he
  · intro he
    simpa only [TakenRegs, IsExceptionTaken, ite_true] using err he

end IsaWitness.Release.Export.L6FormErrorProj
end
