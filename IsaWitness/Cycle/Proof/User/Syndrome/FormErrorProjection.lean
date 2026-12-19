/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Syndrome.QueryProjection

@[expose] public noncomputable section

/-! # User Lane L5C (`M3` A40): `FormErrorProjection` — `ExecInvP` specialization of `ErrorQuiet` -/

open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.User.Effects

namespace IsaWitness.Cycle.Proof.User.Syndrome
set_option autoImplicit false

/-- Specialize `prog_errorQuiet_args` to `ExecInvP I sX` and exact projected-register preservation
on untaken errors (`FormErrorProjection`). -/
theorem formError_runOK2P {I : State → Prop} {sX : State} {E : State → Prop}
    {R ws : List Loc} {cs : List CallKind} {rks : List RaiseKind}
    {Q : ∀ {α : Type}, State → Call α → Prop} {Term : ∀ {α : Type}, Call α → Prop}
    (hSetS : ∀ (g : State → Regs → Regs) (fp : Footprint), (∀ l ∈ fp, l ∈ ws) →
      (∀ r ∈ R, ∀ l ∈ fp, UserView.LocAlg.overlap r l = false) → (∀ s, fp.Frames (g s)) →
      ∀ s, ExecInvP I sX s → ExecInvP I sX { s with regs := g s s.regs })
    (hSameI : ∀ s t : State, t.regs = s.regs → t.mem = s.mem → t.tags = s.tags → I s → I t)
    (hCall : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → ExecInvP I sX s → Q s c → ¬ Term c →
      RunOK2 (ExecInvP I sX) (fun t => projRegs t = projRegs sX) E ((c.run : SailM α) s))
    (hCallT : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → ExecInvP I sX s → Q s c → Term c →
      RunOK2 (fun _ => True) (fun t => projRegs t = projRegs sX) E ((c.run : SailM α) s))
    (hRaise : ∀ (e : exception) s, RaiseKind.of e ∈ rks → ExecInvP I sX s →
      RunOK2 (fun _ => True) (fun t => projRegs t = projRegs sX) E
        (.error (.User e) s : EStateM.Result _ State Unit))
    (p : Prog) (hQ : Prog.ErrorQuiet R Term p) (hW : p.Writes ws) (hC : p.Calls cs)
    (hR : p.Raises rks) (hCh : p.DrawsSafe) (hFr : p.FramesOK) (G : Regs → Prop)
    (hA : p.CallArgs Q G) (s : State) (hs : ExecInvP I sX s) (hg : G s.regs) :
    RunOK2 (fun _ => True) (fun t => projRegs t = projRegs sX) E (p.run s) :=
  prog_errorQuiet_args hSetS (fun s t hr hm ht h => execInvP_same hr (hSameI s t hr hm ht) h)
    hCall hCallT hRaise p hQ hW hC hR hCh hFr G hA s hs hg

end IsaWitness.Cycle.Proof.User.Syndrome
