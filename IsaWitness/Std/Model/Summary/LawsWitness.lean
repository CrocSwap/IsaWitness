module
public import IsaWitness.Std.Model.Summary.Laws
import IsaWitness.Std.Model.LocFrame.Copy
import all IsaWitness.Std.Model.Summary.Laws
import all IsaWitness.Std.Model.Summary.Laws.Core
/-!
# Satisfiability witnesses for the signed S1 laws

Standing rule (Doug, 2026-12-09): a signed statement counts only with a proved witness that its full
hypothesis set is satisfiable. One `example`-free theorem per law with hypotheses, named `<law>_sat`.
Each witness instantiates every binder the hypotheses mention, then proves all hypotheses together.
Laws with no hypotheses (le_refl, le_join_left/right, bot_le, respects_pure/readReg/logEvent/occLabel/
chooseAt/choose, respects_iff_on) need none.
-/

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Kit.Closure (St M)

namespace IsaWitness.Std.SummaryPhase0.Witness

open IsaWitness.Std.SummaryPhase0

theorem le_trans_sat : ∃ σ τ υ : Summary, σ.Le τ ∧ τ.Le υ :=
  ⟨.bot, .bot, .bot, Summary.le_refl _, Summary.le_refl _⟩

theorem join_le_sat : ∃ σ τ υ : Summary, σ.Le υ ∧ τ.Le υ :=
  ⟨.bot, .bot, .bot, Summary.le_refl _, Summary.le_refl _⟩

theorem respects_mono_sat : ∃ (m : M Unit) (σ τ : Summary), Respects m σ ∧ σ.Le τ :=
  ⟨pure (), .bot, .bot, respects_pure (τ := .bot) (), Summary.le_refl _⟩

theorem elChange_of_writes_sat : ∃ (m : M Unit) (σ : Summary), Outside σ.writes (.pstate .EL) ∧ Respects m σ :=
  ⟨pure (), .bot, ⟨(by intro w h; cases h), respects_pure (τ := .bot) ()⟩⟩

theorem respects_bind_sat : ∃ (p : M Unit) (f : Unit → M Unit) (τ : Summary),
    Respects p τ ∧ (∀ a, Respects (f a) τ) :=
  ⟨pure (), fun _ => pure (), .bot, respects_pure (τ := .bot) (), fun _ => respects_pure (τ := .bot) ()⟩

theorem respects_bind_join_sat : ∃ (p : M Unit) (f : Unit → M Unit) (σ υ : Summary),
    Respects p σ ∧ (∀ a, Respects (f a) υ) :=
  ⟨pure (), fun _ => pure (), .bot, .bot, respects_pure (τ := .bot) (), fun _ => respects_pure (τ := .bot) ()⟩

theorem respects_ite_sat : ∃ (c : Prop) (_ : Decidable c) (p q : M Unit) (σ υ : Summary),
    Respects p σ ∧ Respects q υ :=
  ⟨True, inferInstance, pure (), pure (), .bot, .bot, respects_pure (τ := .bot) (), respects_pure (τ := .bot) ()⟩

theorem respects_dite_sat : ∃ (c : Prop) (_ : Decidable c) (p : c → M Unit) (q : ¬ c → M Unit) (σ υ : Summary),
    (∀ h, Respects (p h) σ) ∧ (∀ h, Respects (q h) υ) :=
  ⟨True, inferInstance, fun _ => pure (), fun _ => pure (), .bot, .bot,
    fun _ => respects_pure (τ := .bot) (), fun _ => respects_pure (τ := .bot) ()⟩

theorem respects_tryCatch_sat : ∃ (p : M Unit) (h : Sail.Error ArmFull.exception → M Unit) (τ : Summary),
    Respects p τ ∧ (∀ e, Respects (h e) τ) :=
  ⟨pure (), fun _ => pure (), .bot, respects_pure (τ := .bot) (), fun _ => respects_pure (τ := .bot) ()⟩

/-- A summary that permits everything: all raise kinds, model errors, memory writes, EL change. -/
def top : Summary := ⟨[.gpr ⟨0, by decide⟩], true, RaiseKind.all, [CallKind.write], true⟩

theorem respects_memRead_sat : ∃ τ : Summary, τ.mayFail = true := ⟨top, rfl⟩

theorem respects_throwUser_sat : ∃ (τ : Summary) (e : ArmFull.exception), RaiseKind.of e ∈ τ.raises :=
  ⟨⟨[], false, [.sError], [], false⟩, .Error_SError true, List.mem_singleton_self _⟩

theorem respects_throwFail_sat : ∃ (τ : Summary) (e : Sail.Error ArmFull.exception),
    (∀ u, e ≠ .User u) ∧ τ.mayFail = true :=
  ⟨top, .Assertion "", ⟨(by intro u h; cases h), rfl⟩⟩

/-- `respects_writeReg` on a real register: `X0` (`ref_gpr 0`), with `τ.writes = [gpr 0]`. -/
theorem respects_writeReg_sat : ∃ (r : RegisterRef ArmFull.Regs (BitVec 64)) (x : BitVec 64) (τ : Summary),
    (∀ (rs : ArmFull.Regs) (l : Loc), Outside τ.writes l → Agree [l] rs (r.set x rs)) ∧
    (τ.elChange = false → ∀ rs : ArmFull.Regs, (r.set x rs).PSTATE.EL = rs.PSTATE.EL) := by
  refine ⟨ArmFull.Regs.ref_gpr 0 (by decide), 0, top, ?_, fun h => nomatch h⟩
  intro rs l hO
  have heq : (ArmFull.Regs.ref_gpr 0 (by decide)).set (0 : BitVec 64) rs =
      (Loc.gpr ⟨0, by decide⟩).copy ((ArmFull.Regs.ref_gpr 0 (by decide)).set (0 : BitVec 64) rs) rs := by
    simp only [Loc.copy, ArmFull.Regs.ref_gpr, Fin.getElem_fin, Vector.getElem_set_self]
  rw [heq]
  exact Loc.copy_frame _ l (hO _ (List.mem_singleton_self _)) _ rs

theorem respects_writeByte_sat : ∃ τ : Summary, CallKind.write ∈ τ.calls := ⟨top, List.mem_singleton_self _⟩

theorem respects_call_sat : ∃ (m : M Unit) (σ τ : Summary), Respects m σ ∧ σ.Le τ :=
  ⟨pure (), .bot, top, respects_pure (τ := .bot) (), Summary.bot_le _⟩

theorem respects_closedCS_sat : ∃ τ : Summary,
    (∀ k : RaiseKind, k ∈ τ.raises) ∧ τ.mayFail = true ∧ CallKind.write ∈ τ.calls :=
  ⟨top, RaiseKind.mem_all, rfl, List.mem_singleton_self _⟩

/-- `prog_respects` (S1.4): all six hypotheses together, for a program that raises an SError. -/
theorem prog_respects_sat : ∃ (p : Prog) (ws : List Loc) (cs : List CallKind) (ks : List RaiseKind),
    p.Writes ws ∧ p.Calls cs ∧ p.Raises ks ∧ (∀ k ∈ cs, CallFrames k ws) ∧
    (∀ k ∈ cs, ∀ {α : Type} (c : Call α), c.kind = k →
      ∀ (s : St) (e : ArmFull.exception) (s' : St), (c.run : SailM α) s = .error (.User e) s' →
        RaiseKind.of e ∈ ks) ∧
    (∀ k ∈ cs, k ∉ memWriteKinds → ∀ {α : Type} (c : Call α), c.kind = k → ∀ s : St,
      (resultState ((c.run : SailM α) s)).mem = s.mem ∧ (resultState ((c.run : SailM α) s)).tags = s.tags) :=
  ⟨.raise (fun _ => .Error_SError true), [.gpr ⟨0, by decide⟩], [], [.sError],
    ⟨.raise, .raise, .raise (fun _ => List.mem_singleton_self _), (by intro k hk; cases hk),
      (by intro k hk; cases hk), (by intro k hk; cases hk)⟩⟩

end IsaWitness.Std.SummaryPhase0.Witness
