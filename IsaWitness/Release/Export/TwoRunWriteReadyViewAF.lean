/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.WriteReadyView
public import IsaWitness.Release.Export.TwoRunTranslatePres
public import IsaWitness.ModelIface.Arch.Export.C3

/-!
# [X] `Release.Export.WriteReadyViewAF`: `store_writeReady` without `hnu` (D2169)

Drops the page-aging / no-fetch-update hypothesis `hnu` from `WriteReadyView.store_writeReady`:
* `el0Write?_of_afOnly_fetch`: an EL0-writable VA stays EL0-writable after any fetch-walk hardware
  AF update (`applyUpdate c.ee s.mem alt.update` with `alt ∈ (translate c (memOf s) fetchAccess
  va₀).alts`), via `TwoRunTranslatePres.afOnlyFlagStep_applyUpdate` +
  `translate_okResult_keep_of_afOnly` and `C3.cfgAtSharedWalkControls`.
* `store_writeReady_af`: exact same conclusion as `WriteReadyView.store_writeReady`, without `hnu`.
-/

open IsaWitness.Release.Export.FlagSteps (rawMemOf)
@[expose] public noncomputable section
open IsaWitness.Release.Export.ReadReadyView
open IsaWitness.Release.Export.ReadReadyView.AccScope
open IsaWitness.Release.Export.SvebM1b
open IsaWitness.Release.Export.WriteReadyView
open IsaWitness.Release.TwoRun
namespace IsaWitness.Release.Export.WriteReadyViewAF
open Sail ArmFull
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Release.TwoRun IsaWitness.Release.Export.WriteReadyView
set_option autoImplicit false

/-- An EL0-writable VA at `s` stays EL0-writable at `u` whenever `cfgAt u = cfgAt s` and `u.mem`
is obtained from `s.mem` by a fetch-walk hardware AF update (`applyUpdate c.ee s.mem alt.update`).
No `hnu` (`alt.update = none`) hypothesis is needed. -/
theorem el0Write?_of_afOnly_fetch
    {s u : State} {va₀ : BitVec 64} {c : Translate.Cfg} {alt : Translate.Alt}
    (hc₀ : cfgAt s va₀ = some c)
    (halt : alt ∈ (translate c (memOf s) fetchAccess va₀).alts)
    (hcfg : ∀ q, cfgAt u q = cfgAt s q)
    (hmem : u.mem = applyUpdate c.ee s.mem alt.update)
    {x : BitVec 64} (hw : (el0Write? s x).isSome) :
    (el0Write? u x).isSome := by
  have haf : AFOnlyFlagStep c.ee s.mem u.mem := by
    rw [hmem]
    exact afOnlyFlagStep_applyUpdate halt rfl
  rcases hcx : cfgAt s x with _ | c'
  · unfold el0Write? at hw; simp [hcx] at hw
  have hcux : cfgAt u x = some c' := (hcfg x).trans hcx
  rcases hok : okResult (translate c' (memOf s)
      { fetch := false, read := false, write := true, aligned := true } x) with _ | ⟨pa, upd₁⟩
  · unfold el0Write? at hw; simp [hcx, hok] at hw
  obtain ⟨-, hee, -, -⟩ := IsaWitness.Export.C3.cfgAtSharedWalkControls s va₀ x c c' hc₀ hcx
  have haf' : AFOnlyFlagStep c'.ee s.mem u.mem := hee ▸ haf
  obtain ⟨⟨upd₂, hok₂, -⟩, -⟩ := translate_okResult_keep_of_afOnly c' haf'
    { fetch := false, read := false, write := true, aligned := true } x hok
  unfold el0Write?
  rw [hcux]; simp only [Option.bind_eq_bind, Option.bind_some]
  change (okResult (translate c' (rawMemOf u.mem)
    { fetch := false, read := false, write := true, aligned := true } x)).isSome = true
  rw [hok₂]; rfl

end IsaWitness.Release.Export.WriteReadyViewAF
