/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Defs
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.P.Model.Closure.CS
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
import IsaWitness.ModelIface.Core.P.Model.LocFrame.Copy

public import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Undef1

@[expose] public noncomputable section

/-!
# Effect summaries (S1): proved laws

The S1 statements of the signed Phase-0 statement file
(`docs/armcert/l1-summary-phase0-statements.lean.txt`),
each with its statement text unchanged and a proof in place of its Phase-0 placeholder. Not yet
here:
the S1.4 bridge `prog_respects`. (`respects_memRead` is the S1.3 statement as amended by Doug on
2026-12-09.)
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.SummaryPhase0
set_option autoImplicit false

open IsaWitness.Std
open IsaWitness.Std.Kit.Closure (St M)
open IsaWitness.Std.Kit.Closure.CS (ClosedCS)
section Bridge
open IsaWitness.Std.UserView.LocAlg

/-- Unfold the head constant of a `Respects m τ` goal's program (a model draw generator). -/
local elab "unfold_head" : tactic => Lean.Elab.Tactic.withMainContext do
  let t ← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)
  let some m := (if t.isAppOfArity ``Respects 3 then some (t.getArg! 1) else
      none) | Lean.throwError "not Respects"
  let some c := m.getAppFn.constName? | Lean.throwError "no head"
  Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent c)))

/-- Closure steps for draw generators, at reducible transparency (cheap to fail); `unfold_head`
exposes the
next generator, draw primitive or `internal_pick_at`. -/
local macro "draw_close" hf:term : tactic => `(tactic| repeat' first
  | with_reducible exact respects_pure _
  | with_reducible exact respects_chooseAt _ _
  | with_reducible exact respects_unreachable $hf
  | with_reducible refine respects_bind _ _ ?_ (fun _ => ?_)
  | (exfalso; contradiction)
  | split
  | exact respects_chooseAt _ _
  | exact respects_pure _
  | exact respects_unreachable $hf
  | unfold_head
  | refine respects_bind _ _ ?_ (fun _ => ?_))

set_option maxHeartbeats 4000000 in
/-- Every draw respects any summary that allows model errors (an empty `range` or pick list is
  `Unreachable`). -/
theorem respects_undef {α : Type} {τ : Summary} (hf : τ.mayFail = true) (u : Undef α) (l :
    ChoiceLabel) :
    Respects (u.run l) τ := by
  cases u with
  | range lo hi =>
    simp only [Undef.run, undefined_range_at, PreSail.undefined_range_at]
    draw_close hf
  | model g =>
    cases g with
    | «AccessDescriptor» => exact UndefLaws.«respects_mg_AccessDescriptor» hf l
    | «ExceptionRecord» => exact UndefLaws.«respects_mg_ExceptionRecord» hf l
    | «PASpace» => exact UndefLaws.«respects_mg_PASpace» hf l
    | «FPType» => exact UndefLaws.«respects_mg_FPType» hf l
  | _ => simp only [Undef.run]; draw_close hf

theorem prog_respects (p : Prog) (ws : List Loc) (cs : List CallKind) (ks : List RaiseKind)
    (hw : p.Writes ws) (hc : p.Calls cs) (hr : p.Raises ks) (hfo : p.FramesOK)
    (hcf : ∀ k ∈ cs, CallFrames k ws)
    (hcr : ∀ k ∈ cs, ∀ {α : Type} (c : Call α), c.kind = k →
      ∀ (s : St) (e : ArmFull.exception) (s' : St), (c.run : SailM α) s = .error (.User e) s' →
        RaiseKind.of e ∈ ks)
    (hcm : ∀ k ∈ cs, k ∉ memWriteKinds → ∀ {α : Type} (c : Call α), c.kind = k → ∀ s : St,
      (resultState ((c.run : SailM α) s)).mem = s.mem ∧ (resultState ((c.run : SailM α) s)).tags =
          s.tags) :
    Respects p.run ⟨ws, true, ks, cs, true⟩ := by
  -- a call of a listed kind
  have hcall : ∀ {α : Type} (c : Call α), c.kind ∈ cs → Respects c.run ⟨ws, true, ks, cs, true⟩ :=
      by
    intro α c hk s0
    refine ⟨(fun l hl => hcf _ hk c rfl s0 l hl), (fun h => by cases h), (fun e s' he =>
        hcr _ hk c rfl s0 e s' he),
      (fun h => by cases h), (fun hm => ?_)⟩
    have hnm : c.kind ∉ memWriteKinds := fun hmem => hm _ hmem hk
    exact hcm _ hk hnm c rfl s0
  induction p with
  | done => exact respects_pure ()
  | setRegs g fp k ih =>
    cases hw with | setRegs hfp hw' => ?_
    cases hc with | setRegs hc' => ?_
    cases hr with | setRegs hr' => ?_
    cases hfo with | setRegs hfs hfo' => ?_
    refine respects_getBind _ fun s => ?_
    have step : RespectsResult (α := Unit) ⟨ws, true, ks, cs, true⟩ s (.ok ()
        { s with regs := g s s.regs }) := by
      exact rr_okStep (fun l hl => agree_of_frames (hfs s) (fun w hw => hl w (hfp w hw)) s.regs) rfl
          rfl rfl
    exact rr_mono (rr_seq step rfl (ih hw' hc' hr' hfo' _)) (Summary.join_le (Summary.le_refl _)
        (Summary.le_refl _))
  | bump site k ih =>
    cases hw with | bump hw' => ?_
    cases hc with | bump hc' => ?_
    cases hr with | bump hr' => ?_
    cases hfo with | bump hfo' => ?_
    exact respects_bind _ _ (respects_occLabel site) (fun _ => ih hw' hc' hr' hfo')
  | skip sites k ih =>
    cases hw with | skip hw' => ?_
    cases hc with | skip hc' => ?_
    cases hr with | skip hr' => ?_
    cases hfo with | skip hfo' => ?_
    refine respects_getBind _ fun s => ?_
    exact respects_bind _ _ (respects_skipSites _) (fun _ => ih hw' hc' hr' hfo') s
  | peek f k ih =>
    cases hw with | peek hw' => ?_
    cases hc with | peek hc' => ?_
    cases hr with | peek hr' => ?_
    cases hfo with | peek hfo' => ?_
    exact respects_getBind _ fun s => ih _ (hw' _) (hc' _) (hr' _) (hfo' _) s
  | choose site u k ih =>
    cases hw with | choose hw' => ?_
    cases hc with | choose hc' => ?_
    cases hr with | choose hr' => ?_
    cases hfo with | choose hfo' => ?_
    exact respects_bind _ _ (respects_occLabel site)
      (fun l => respects_bind _ _ (respects_undef rfl u l) (fun v =>
                  ih v (hw' v) (hc' v) (hr' v) (hfo' v)))
  | test c t e iht ihe =>
    cases hw with | test hwt hwe => ?_
    cases hc with | test hct hce => ?_
    cases hr with | test hrt hre => ?_
    cases hfo with | test hft hfe => ?_
    refine respects_getBind _ fun s => ?_
    show RespectsResult _ s ((if c s then t.run else e.run) s)
    split
    · exact iht hwt hct hrt hft s
    · exact ihe hwe hce hre hfe s
  | call c k ih =>
    cases hw with | call hw' => ?_
    cases hc with | call hk hc' => ?_
    cases hr with | call hr' => ?_
    cases hfo with | call hfo' => ?_
    refine respects_getBind _ fun s => ?_
    exact respects_bind _ _ (hcall (c s) (hk s)) (fun v => ih v (hw' v) (hc' v) (hr' v) (hfo' v)) s
  | raise e =>
    cases hr with | raise hr' => ?_
    exact respects_getBind _ fun s => rr_throwUser (hr' s)

end Bridge

end IsaWitness.Std.SummaryPhase0
