/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.FormValid

/-!
# Monotonicity of per-program census facts (D739 stream C, lane-c)

`Prog.Raises` is monotone in the kind list and `Prog.CallArgs` in the call condition, so a census
condition stated by a Forms instance transfers to any weaker Cycle condition.
-/

set_option autoImplicit false
namespace IsaWitness.Cycle.Proof.CensusMono
open IsaWitness.Std

public section

theorem raises_mono {ks ks' : List RaiseKind} (h : ∀ k ∈ ks, k ∈ ks') {p : Prog}
    (hp : p.Raises ks) : p.Raises ks' := by
  induction hp with
  | done => exact .done
  | setRegs _ ih => exact .setRegs ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose _ ih => exact .choose ih
  | test _ _ iht ihe => exact .test iht ihe
  | call _ ih => exact .call ih
  | raise he => exact .raise (fun s => h _ (he s))

theorem callArgs_mono {Q Q' : ∀ {α : Type}, State → Call α → Prop}
    (hQ : ∀ {α : Type} (u : State) (c : Call α), Q u c → Q' u c) :
    ∀ (p : Prog) (G : IsaWitness.ModelIface.Model.Regs → Prop),
      p.CallArgs Q G → p.CallArgs Q' G
  | .done, _, _ => trivial
  | .setRegs _ _ k, _, h => callArgs_mono hQ k _ h
  | .bump _ k, _, h => callArgs_mono hQ k _ h
  | .skip _ k, _, h => callArgs_mono hQ k _ h
  | .peek _ k, _, h => fun v => callArgs_mono hQ (k v) _ (h v)
  | .choose _ _ k, _, h => fun v => callArgs_mono hQ (k v) _ (h v)
  | .test _ t e, _, h => ⟨callArgs_mono hQ t _ h.1, callArgs_mono hQ e _ h.2⟩
  | .call _ k, _, h =>
    ⟨fun s hs => hQ _ _ (h.1 s hs), fun v => callArgs_mono hQ (k v) _ (h.2 v)⟩
  | .raise _, _, _ => trivial

end

end IsaWitness.Cycle.Proof.CensusMono
