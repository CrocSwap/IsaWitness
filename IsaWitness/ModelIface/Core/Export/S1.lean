/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.P.Model.Summary.Laws

public section

/-! [X] (SPRINT-90, Release input) The 28 theorems of the signed statement S1 (`s1-summary`,
docs/statements/s1-D665/amended), statements verbatim, each proved by the Core.P theorem of the same
name (`IsaWitness.Std.SummaryPhase0`). Imported only by Release (C8). -/
open IsaWitness.Std IsaWitness.Std.SummaryPhase0
open IsaWitness.Std.Kit.Closure (St M)
open IsaWitness.Std.Kit.Closure.CS (ClosedCS)
open IsaWitness.Std.UserView.LocAlg
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

namespace IsaWitness.Export.S1

variable {τ : Summary}

theorem Summary.le_refl (σ : Summary) : σ.Le σ :=
  by first
    | exact @IsaWitness.Std.SummaryPhase0.Summary.le_refl
    | (intros; apply IsaWitness.Std.SummaryPhase0.Summary.le_refl <;> assumption)

theorem Summary.le_trans {σ τ υ : Summary} : σ.Le τ → τ.Le υ → σ.Le υ :=
  by first
    | exact @IsaWitness.Std.SummaryPhase0.Summary.le_trans
    | (intros; apply IsaWitness.Std.SummaryPhase0.Summary.le_trans <;> assumption)

theorem Summary.le_join_left (σ τ : Summary) : σ.Le (σ.join τ) :=
  by first
    | exact @IsaWitness.Std.SummaryPhase0.Summary.le_join_left
    | (intros; apply IsaWitness.Std.SummaryPhase0.Summary.le_join_left <;> assumption)

theorem Summary.le_join_right (σ τ : Summary) : τ.Le (σ.join τ) :=
  by first
    | exact @IsaWitness.Std.SummaryPhase0.Summary.le_join_right
    | (intros; apply IsaWitness.Std.SummaryPhase0.Summary.le_join_right <;> assumption)

theorem Summary.join_le {σ τ υ : Summary} : σ.Le υ → τ.Le υ → (σ.join τ).Le υ :=
  by first
    | exact @IsaWitness.Std.SummaryPhase0.Summary.join_le
    | (intros; apply IsaWitness.Std.SummaryPhase0.Summary.join_le <;> assumption)

theorem Summary.bot_le (σ : Summary) : Summary.bot.Le σ :=
  by first
    | exact @IsaWitness.Std.SummaryPhase0.Summary.bot_le
    | (intros; apply IsaWitness.Std.SummaryPhase0.Summary.bot_le <;> assumption)

theorem respects_iff_on {α : Type} (m : M α) (σ : Summary) :
    Respects m σ ↔ RespectsOn (fun _ => True) m σ :=
  by first
    | exact @IsaWitness.Std.SummaryPhase0.respects_iff_on
    | (intros; apply IsaWitness.Std.SummaryPhase0.respects_iff_on <;> assumption)

theorem respects_mono {α : Type} {m : M α} {σ τ : Summary} : Respects m σ → σ.Le τ → Respects m τ :=
  by first
    | exact @IsaWitness.Std.SummaryPhase0.respects_mono
    | (intros; apply IsaWitness.Std.SummaryPhase0.respects_mono <;> assumption)

theorem elChange_of_writes {α : Type} {m : M α} {σ : Summary} (h : Outside σ.writes (.pstate .EL)) :
    Respects m σ → Respects m { σ with elChange := false } :=
  by first
    | exact @IsaWitness.Std.SummaryPhase0.elChange_of_writes
    | (intros; apply IsaWitness.Std.SummaryPhase0.elChange_of_writes <;> assumption)

theorem respects_pure {α : Type} (a : α) : Respects (pure a : M α) τ :=
  by first
    | exact @IsaWitness.Std.SummaryPhase0.respects_pure
    | (intros; apply IsaWitness.Std.SummaryPhase0.respects_pure <;> assumption)

theorem respects_bind {α β : Type} (p : M α) (f : α → M β) :
    Respects p τ → (∀ a, Respects (f a) τ) → Respects (p >>= f) τ :=
  by first
    | exact @IsaWitness.Std.SummaryPhase0.respects_bind
    | (intros; apply IsaWitness.Std.SummaryPhase0.respects_bind <;> assumption)

theorem respects_bind_join {α β : Type} {σ υ : Summary} (p : M α) (f : α → M β) :
    Respects p σ → (∀ a, Respects (f a) υ) → Respects (p >>= f) (σ.join υ) :=
  by first
    | exact @IsaWitness.Std.SummaryPhase0.respects_bind_join
    | (intros; apply IsaWitness.Std.SummaryPhase0.respects_bind_join <;> assumption)

theorem respects_ite {α : Type} {σ υ : Summary} (c : Prop) [Decidable c] (p q : M α) :
    Respects p σ → Respects q υ → Respects (if c then p else q) (σ.join υ) :=
  by first
    | exact @IsaWitness.Std.SummaryPhase0.respects_ite
    | (intros; apply IsaWitness.Std.SummaryPhase0.respects_ite <;> assumption)

theorem respects_dite {α : Type} {σ υ : Summary} (c : Prop) [Decidable c] (p : c → M α)
    (q : ¬ c → M α) :
    (∀ h, Respects (p h) σ) → (∀ h, Respects (q h) υ) → Respects (dite c p q) (σ.join υ) :=
  by first
    | exact @IsaWitness.Std.SummaryPhase0.respects_dite
    | (intros; apply IsaWitness.Std.SummaryPhase0.respects_dite <;> assumption)

theorem respects_tryCatch {α : Type} (p : M α) (h : Sail.Error ArmFull.exception → M α) :
    Respects p τ → (∀ e, Respects (h e) τ) → Respects (EStateM.tryCatch p h : M α) τ :=
  by first
    | exact @IsaWitness.Std.SummaryPhase0.respects_tryCatch
    | (intros; apply IsaWitness.Std.SummaryPhase0.respects_tryCatch <;> assumption)

theorem respects_readReg {α : Type} (r : RegisterRef ArmFull.Regs α) :
    Respects (readReg r : M α) τ :=
  by first
    | exact @IsaWitness.Std.SummaryPhase0.respects_readReg
    | (intros; apply IsaWitness.Std.SummaryPhase0.respects_readReg <;> assumption)

theorem respects_logEvent (e : Sail.ConcurrencyInterfaceV1.Event) :
    Respects (Sail.ConcurrencyInterfaceV1.PreSail.logEvent e : M Unit) τ :=
  by first
    | exact @IsaWitness.Std.SummaryPhase0.respects_logEvent
    | (intros; apply IsaWitness.Std.SummaryPhase0.respects_logEvent <;> assumption)

theorem respects_occLabel (n : Nat) : Respects (occLabel n : M ChoiceLabel) τ :=
  by first
    | exact @IsaWitness.Std.SummaryPhase0.respects_occLabel
    | (intros; apply IsaWitness.Std.SummaryPhase0.respects_occLabel <;> assumption)

theorem respects_chooseAt (q : Sail.Primitive) (l : ChoiceLabel) :
    Respects (Sail.ConcurrencyInterfaceV1.PreSail.chooseAt q l : M q.reflect) τ :=
  by first
    | exact @IsaWitness.Std.SummaryPhase0.respects_chooseAt
    | (intros; apply IsaWitness.Std.SummaryPhase0.respects_chooseAt <;> assumption)

theorem respects_choose (q : Sail.Primitive) :
    Respects (Sail.ConcurrencyInterfaceV1.PreSail.choose q : M q.reflect) τ :=
  by first
    | exact @IsaWitness.Std.SummaryPhase0.respects_choose
    | (intros; apply IsaWitness.Std.SummaryPhase0.respects_choose <;> assumption)

theorem respects_memRead {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak) (h : τ.mayFail = true) :
    Respects (Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read req : M _) τ :=
  by first
    | exact @IsaWitness.Std.SummaryPhase0.respects_memRead
    | (intros; apply IsaWitness.Std.SummaryPhase0.respects_memRead <;> assumption)

theorem respects_throwUser {α : Type} (e : ArmFull.exception) (h : RaiseKind.of e ∈ τ.raises) :
    Respects (EStateM.throw (.User e) : M α) τ :=
  by first
    | exact @IsaWitness.Std.SummaryPhase0.respects_throwUser
    | (intros; apply IsaWitness.Std.SummaryPhase0.respects_throwUser <;> assumption)

theorem respects_throwFail {α : Type} (e : Sail.Error ArmFull.exception) (hu : ∀ u, e ≠ .User u)
    (h : τ.mayFail = true) : Respects (EStateM.throw e : M α) τ :=
  by first
    | exact @IsaWitness.Std.SummaryPhase0.respects_throwFail
    | (intros; apply IsaWitness.Std.SummaryPhase0.respects_throwFail <;> assumption)

theorem respects_writeReg {α : Type} (r : RegisterRef ArmFull.Regs α) (x : α)
    (hw : ∀ (rs : ArmFull.Regs) (l : Loc), Outside τ.writes l → Agree [l] rs (r.set x rs))
    (hel : τ.elChange = false → ∀ rs : ArmFull.Regs, (r.set x rs).PSTATE.EL = rs.PSTATE.EL) :
    Respects (writeReg r x : M PUnit) τ :=
  by first
    | exact @IsaWitness.Std.SummaryPhase0.respects_writeReg
    | (intros; apply IsaWitness.Std.SummaryPhase0.respects_writeReg <;> assumption)

theorem respects_writeByte (a : Nat) (v : BitVec 8) (h : CallKind.write ∈ τ.calls) :
    Respects (Sail.ConcurrencyInterfaceV1.PreSail.writeByte a v : M PUnit) τ :=
  by first
    | exact @IsaWitness.Std.SummaryPhase0.respects_writeByte
    | (intros; apply IsaWitness.Std.SummaryPhase0.respects_writeByte <;> assumption)

theorem respects_call {α : Type} {σ : Summary} (m : M α) (hm : Respects m σ) (hle : σ.Le τ) :
    Respects m τ :=
  by first
    | exact @IsaWitness.Std.SummaryPhase0.respects_call
    | (intros; apply IsaWitness.Std.SummaryPhase0.respects_call <;> assumption)

theorem respects_closedCS (hr : ∀ k : RaiseKind, k ∈ τ.raises) (hf : τ.mayFail = true)
    (hm : CallKind.write ∈ τ.calls) : ClosedCS (RespectsP τ) :=
  by first
    | exact @IsaWitness.Std.SummaryPhase0.respects_closedCS
    | (intros; apply IsaWitness.Std.SummaryPhase0.respects_closedCS <;> assumption)

theorem prog_respects (p : Prog) (ws : List Loc) (cs : List CallKind) (ks : List RaiseKind)
    (hw : p.Writes ws) (hc : p.Calls cs) (hr : p.Raises ks) (hfo : p.FramesOK)
    (hcf : ∀ k ∈ cs, CallFrames k ws)
    (hcr : ∀ k ∈ cs, ∀ {α : Type} (c : Call α), c.kind = k →
      ∀ (s : St) (e : ArmFull.exception) (s' : St), (c.run : SailM α) s = .error (.User e) s' →
        RaiseKind.of e ∈ ks)
    (hcm : ∀ k ∈ cs, k ∉ memWriteKinds → ∀ {α : Type} (c : Call α), c.kind = k → ∀ s : St,
      (resultState ((c.run : SailM α) s)).mem = s.mem ∧
        (resultState ((c.run : SailM α) s)).tags = s.tags) :
    Respects p.run ⟨ws, true, ks, cs, true⟩ :=
  by first
    | exact @IsaWitness.Std.SummaryPhase0.prog_respects
    | (intros; apply IsaWitness.Std.SummaryPhase0.prog_respects <;> assumption)

end IsaWitness.Export.S1
