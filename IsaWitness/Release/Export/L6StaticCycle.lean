/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6OtherActual
public import IsaWitness.Release.Export.L6PrimitiveGuards
public import IsaWitness.Release.Export.L6CheckedFaultFamilies
public import IsaWitness.Release.Export.L6CheckedFpImm
public import IsaWitness.Release.Export.L6SveOrder
public import IsaWitness.Release.Export.L6DirectExit
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.L6EntryFlags
import IsaWitness.ModelIface.Step.Export.L6Bti
import IsaWitness.ModelIface.Step.Export.L6SyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.L6Retry IsaWitness.Release.Export.L6Primitive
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

def staticForms : List Form :=
  ((integerForms ++ formsFaultFamilies) ++ formsFpImm) ++ [Sve.Cntd.form]

theorem staticChecked : CheckedFaults staticForms :=
  ((checkedIntegerForms.append checkedFaultFamilies).append checkedFpImmFaults).append checkedCntd

private theorem allowed {α : Type} (a : Call α) (s : State)
    (hk : a.kind = .takeException ∨ a.kind ∈ simpleKinds) : LandScopeQ357S s a := by
  cases a with
  | sys op => cases op <;> simp [Call.kind, simpleKinds] at hk
  | defect op => simp [Call.kind, simpleKinds] at hk
  | _ => exact ⟨⟨trivial, trivial⟩, trivial⟩

private theorem scopeFromCalls {ks : List CallKind} (sub : ∀ k ∈ nonDirect ks, k ∈ simpleKinds)
    {p : Prog} (hc : p.Calls ks) (G : IsaWitness.ModelIface.Model.Regs → Prop) :
    p.CallArgs @LandScopeQ357S G := by
  induction hc generalizing G with
  | done | raise => exact trivial
  | setRegs _ ih | bump _ ih | skip _ ih => exact ih _
  | peek _ ih | choose _ ih => exact fun v => ih v _
  | test _ _ iht ihe => exact ⟨iht _, ihe _⟩
  | call hck _ ih =>
    refine ⟨fun s _ => allowed _ _ ?_, fun v => ih v _⟩
    apply Classical.byContradiction
    intro neither
    have ne := fun h => neither (.inl h)
    exact neither (.inr (sub _ (List.mem_filter.mpr ⟨hck s, by simpa using ne⟩)))

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s result : State} {c : Translate.Cfg} {acc : AccessDescriptor}

omit [SailReal.Laws real] in
theorem staticScope (H : S3HypFullG fullInventory inv s c acc)
    (covered : ∀ f W, inv f = some W → f ∈ staticForms) :
    S3RunScope real @LandScopeQ357S inv s := by
  intro f x r drawn w d cs reach form
  have h := staticChecked _ (covered _ _ d.inInv) _ (H.invCanon _ _ d.inInv)
  exact scopeFromCalls h.1 (d.witness.effects.calls_ok cs form.1 real d.fields) _

theorem staticRegs (H : S3HypFullG fullInventory inv s c acc)
    (covered : ∀ f W, inv f = some W → f ∈ staticForms) : OtherFormRegs real inv s := by
  apply otherFormRegs_of_faultCases H directEntry
  intro f x drawn w r d cs reach form
  exact .inr (staticChecked.faultCase H reach form (covered _ _ d.inInv) (simpleCalls _ _))

theorem staticCycle (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (hCfg : CfgScope s) (wr : WitnessedRetry inv s c acc)
    (covered : ∀ f W, inv f = some W → f ∈ staticForms)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () result)
    (nz : result.regs.PSTATE.EL ≠ 0#2) : projRegs result = projRegs s := by
  have H := l1CycleStart357S_toS3HypFullG start
  exact otherCycle_actual IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    start hCfg wr (staticScope H covered) hc nz (staticRegs H covered)

end IsaWitness.Release.Export.L6Faults
