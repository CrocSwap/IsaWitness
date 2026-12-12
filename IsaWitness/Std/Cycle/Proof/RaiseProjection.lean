/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Cycle.Proof.S3ProjAgree
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Cycle.Proof.ErrorQuiet
public import IsaWitness.Std.Cycle.Proof.S3ProjQuietRun
import all IsaWitness.Std.Cycle.Proof.S3ProjQuietRun
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- A visible write before an undefined error cannot be ignored.
The two call premises distinguish continuations that may still raise. -/
public theorem error_projection {E : State → Prop} {ws : List Loc} {cs : List CallKind} {rks : List RaiseKind}
    {Q : ∀ {α : Type}, State → Call α → Prop} {Term : ∀ {α : Type}, Call α → Prop} (sX : State) (W : Footprint)
    (hWd : W.Pairwise Exception.Disj) (hwW : ∀ l ∈ ws, l ∈ W) (hws : ∀ l ∈ ws, l ∈ s3DataLocs)
    (hCall : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → ExecInvP W sX s → projRegs s = projRegs sX → Q s c →
      ¬ Term c → RunOK2 (ExecInvP W sX) (fun u => projRegs u = projRegs sX) E ((c.run : SailM α) s))
    (hLast : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → ExecInvP W sX s → projRegs s = projRegs sX → Q s c →
      Term c → RunOK2 (fun _ => True) (fun u => projRegs u = projRegs sX) E ((c.run : SailM α) s))
    (hr : ∀ e : exception, RaiseKind.of e ∈ rks → AllowedExc e ∧ IsExceptionTaken e = false)
    (p : Prog) (hQ : p.ErrorQuiet (Exception.Iesb.entryReadLocs ++ userLocs) Term)
    (hW : p.Writes ws) (hC : p.Calls cs) (hR : p.Raises rks) (hCh : p.DrawsSafe)
    (hA : p.CallArgs Q (fun _ => True)) {s u : State} (hs : ExecInvP W sX s)
    {e : exception} (he : p.run s = .error (.User e) u) :
    if IsExceptionTaken e then E u else projRegs u = projRegs sX := by
  have result := prog_errorQuiet_args (Is := ExecInvP W sX) (Iw := fun u => projRegs u = projRegs sX)
    (E := E) (R := Exception.Iesb.entryReadLocs ++ userLocs) (ws := ws) (Term := @Term)
    (fun g fp hfp hd fr s hs =>
      ⟨execInvW_set W hWd g fp (fun l hl => hwW l (hfp l hl)) (fun l hl => hws l (hfp l hl))
        (fun r hr => hd r (List.mem_append_left _ hr)) fr s hs.1,
       fun k hk => UserView.LocAlg.agreeAt_trans (hs.2 k hk)
        (agree_of_disjointP (fr s) (fun r hr => hd r (List.mem_append_right _ hr)) s.regs k hk)⟩)
    (fun _ _ hr hm ht h => ⟨execInvW_same hr hm ht h.1, by rw [hr]; exact h.2⟩)
    (fun c u hk hi hq => hCall c u hk hi (projRegs_of_execInvP hi) hq)
    (fun c u hk hi hq => hLast c u hk hi (projRegs_of_execInvP hi) hq)
    (fun ex u hk hi => by
      have ha := hr ex hk
      exact ⟨ha.1, by rw [ha.2]; exact projRegs_of_execInvP hi⟩)
    p hQ hW hC hR hCh _ hA s hs trivial
  rw [he] at result
  exact result.2

end IsaWitness.Std.Cycle.Proof

