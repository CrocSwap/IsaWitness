/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.BodyPath
public import IsaWitness.ModelIface.Decode.FormsStep.SveAccessBase
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw

public section
open Sail ArmFull ArmFull.Functions
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

private theorem skipLog (ks : List Nat) (s : State) :
    (skipState ks s).events = s.events ∧ (skipState ks s).mem = s.mem ∧
    (skipState ks s).tags = s.tags := by
  induction ks generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons k ks ih => exact ih (bumpState k s)

variable [hReg : IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
variable [hSimd : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hAe : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hEnd : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hBti : IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hTrap : IsaWitness.ModelIface.ModelFacts.Kit.SveAccess.Trap.Facts]

private theorem onlyTrap {α : Type} (c : Call α)
    (h : c.kind ∈ [.branchTargetException, .fpAccessTrap, .takeException]) (s : State) :
    ∃ e t, c.run s = .error e t := by
  cases c with
  | exc e =>
    cases e with
    | branchTargetException va => exact (hAe.ae_bte va).err s
    | fpAccessTrap el => exact ae_fpTrap_u el s
    | takeException el rec pc off => exact (hAe.ae_take el rec pc off).err s
    | _ => simp [Call.kind, Exc.kind] at h
  | mem m => cases m <;> simp [Call.kind, Mem.Call.kind] at h
  | sys op => cases op <;> simp [Call.kind] at h
  | userSys op => cases op <;> simp [Call.kind] at h
  | _ => simp [Call.kind] at h

variable [hProg : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
  [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]

theorem regOkQuiet {p : Prog}
    (calls : p.Calls [.branchTargetException, .fpAccessTrap, .takeException]) :
    p.DrawsSafe → ∀ {s t : State}, p.run s = .ok () t →
      t.events = s.events ∧ t.mem = s.mem ∧ t.tags = s.tags := by
  induction calls with
  | done => intro _ s t h; rw [hProg.run_done] at h; cases h; exact ⟨rfl, rfl, rfl⟩
  | setRegs _ ih => intro d s t h; rw [hProg.run_setRegs] at h; have eq := ih d h; exact eq
  | bump _ ih => intro d s t h; rw [hProg.run_bump] at h; have eq := ih d h; exact eq
  | skip _ ih =>
    intro d s t h
    rw [hProg.run_skip] at h
    obtain ⟨e, m, a⟩ := ih d h
    rw [e, m, a]
    exact skipLog _ _
  | peek _ ih => intro d s t h; rw [hProg.run_peek] at h; exact ih _ (d _) h
  | @choose α site u k _ ih =>
    intro d s t h
    obtain ⟨v, eq⟩ := hDraw.undef_pure u d.1 (nextLabel site s) (bumpState site s)
    rw [hProg.run_choose, eq] at h
    exact ih v (d.2 v) (s := bumpState site s) h
  | test _ _ l r =>
    intro d s t h
    rw [hProg.run_test] at h
    split at h
    · exact l d.1 h
    · exact r d.2 h
  | call hc _ _ =>
    intro _ s t h
    obtain ⟨e, u, eq⟩ := onlyTrap _ (hc s) s
    rw [hProg.run_call, eq] at h
    cases h
  | raise => intro _ s t h; rw [hProg.run_raise] at h; cases h

end IsaWitness.Std.SveV1
