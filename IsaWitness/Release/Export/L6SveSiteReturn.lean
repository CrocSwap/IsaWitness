/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.V.Exception
public import IsaWitness.Release.Export.L6SveSelectedSafe
public import IsaWitness.Release.Export.SveV1.V.Retire
import IsaWitness.Release.Export.SveV1.Step

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Exception.SvcDecode
open IsaWitness.Chip IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 22000
attribute [local instance] stepSupplier

variable {real : Type} [SailReal real] {s f x z t : State} {w : BitVec 32} {k : DeltaKey}
  {c : Translate.Cfg} {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {base : Nat}

theorem takenReady (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s f x drawn w) (hit : w &&& k.desc.mask = k.desc.value)
    (bad : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
      .error (.User (.Error_ExceptionTaken ())) z) :
    CycleEpilogueReady z := by
  cases (selectedAtReach (real := real) H matched reach hit).1.outcome with
  | normal _ eq _ | undef _ eq _ => rw [bad] at eq; cases eq
  | taken _ eq ep => rw [bad] at eq; cases eq; exact ep

theorem siteReturn (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (site : (s.regs._PC.toNat - base, w, k) ∈ Libc.sites)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (obs : cycleA64Word s = some w) (above : t.regs.PSTATE.EL ≠ EL0) :
    ∃ drawn f x z, ReachExec s f x drawn w ∧
      (((__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
        .error (.User (.Error_Undefined ())) z ∧ execHandler drawn.1 drawn.2
          (.Error_Undefined ()) z = .error (.User (.Error_ExceptionTaken ())) t) ∨
       ((__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
        .error (.User (.Error_ExceptionTaken ())) z ∧ CycleEpilogueReady z ∧
        userEnd z = .ok () t ∧ z.regs.PSTATE.EL ≠ EL0 ∧
        z.regs.bank_BitVec_64 (elrOf z.regs.PSTATE.EL) = s.regs._PC ∧ SiteFault k w x z)) := by
  obtain ⟨_, _, addr, drawn, f, x, z, reach, _, path⟩ := siteException H matched site ok obs above
  refine ⟨drawn, f, x, z, reach, path.imp_right ?_⟩
  rintro ⟨bad, done, fault⟩
  have ep := takenReady H matched reach (libcHit site) bad
  obtain ⟨bank, level, _⟩ := endControls ep.1 done
  rw [bank, level] at addr
  exact ⟨bad, ep, done, fun eq => above (level.trans eq), addr, fault⟩

theorem siteElr (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (site : (s.regs._PC.toNat - base, w, k) ∈ Libc.sites)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (above : t.regs.PSTATE.EL ≠ EL0) :
    t.regs.bank_BitVec_64 (elrOf t.regs.PSTATE.EL) = s.regs._PC := by
  obtain ⟨u, top, _, path⟩ := sveCycleFacts real H matched aligned view k (libcHit site)
  rw [ok] at top
  cases top
  rcases path with ⟨absent, _⟩ | ⟨seen, _⟩
  · exact (interruptReturn H matched aligned view ok absent).2.2.1
  · exact (siteException H matched site ok seen above).2.2.1

end IsaWitness.Std.SveV1
