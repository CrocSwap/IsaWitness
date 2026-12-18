/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Card.St
public import IsaWitness.Release.Function.IsCanonical.Code
public import IsaWitness.Release.Export.LineCert.LoopRun

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Call IsaWitness.Std.UserView.Abi
open IsaWitness.Release.Export IsaWitness.Release.Export.LineCert
open IsaWitness.Release.TwoRun.CalleeSummary
open IsaWitness.Release.Export.UserCallView (userCallView)
namespace IsaWitness.Release.Function.IsCanonical.Card
set_option autoImplicit false

private def raw (k : Nat) : Nat :=
  (img (4*k)).toNat + 256 * ((img (4*k+1)).toNat + 256 *
    ((img (4*k+2)).toNat + 256 * ((img (4*k+3)).toNat + 256 * 0)))

private theorem census : (List.range 57).all (fun k =>
    k == 25 || k == 35 || k == 41 || k == 55 ||
    (BitVec.ofNat 32 (raw k)).extractLsb' 26 6 != 0b100101#6) = true := by
  decide +kernel

/-- All four call sites are excluded, including the cold call at word 55. -/
theorem noCall [IsaWitness.ModelIface.Step.StepFacts] (s : State) (p : VA) (k : Nat) (hk : k < 57)
    (h25 : k ≠ 25) (h35 : k ≠ 35) (h41 : k ≠ 41) (h55 : k ≠ 55)
    (hpc : s.regs._PC = p + BitVec.ofNat 64 (4*k))
    (hc : Step.CodeImg (seeReset s) p codeLen img) :
    blTarget (userCallView s).toCallView = none := by
  have nb := List.all_eq_true.mp census k (List.mem_range.mpr hk)
  simp [h25, h35, h41, h55] at nb
  have hb : ∀ i, i < codeLen →
      (userCallView s).toView.mem (p + BitVec.ofNat 64 i) = some (img i) := by
    intro i hi
    show Translate.el0ReadByte? s _ = _
    rw [← SeeResetView.el0ReadByte?_seeReset]
    exact (hc i hi).1
  have a : ∀ n : Nat, addr (p + BitVec.ofNat 64 n) 1 = p + BitVec.ofNat 64 (n + 1) := by
    intro n
    unfold addr
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  have hr : readLE (userCallView s).toView (userCallView s).pc 4 = some (raw k) := by
    show readLE _ s.regs._PC 4 = _
    rw [hpc]
    have : codeLen = 228 := rfl
    simp only [readLE, a, hb (4*k) (by omega), hb (4*k+1) (by omega),
      hb (4*k+2) (by omega), hb (4*k+3) (by omega), Option.bind_eq_bind, Option.bind_some,
      Option.pure_def]
    rfl
  unfold blTarget
  rw [hr]
  exact ite_eq_right nb

variable {real : Type} [SailReal real]
  {R : MapRef} {lb : VA} {imgs : List (VA × Nat × (Nat → BitVec 8))}
  {Terminal : CardSt (real := real) R lb imgs → Prop}
  {calls : List (VA × Σ σ : Type, CallContractW σ)}

/-- Erase call-aware steps on a segment whose ordinary prefixes exclude a BL. -/
theorem plain {s t : CardSt (real := real) R lb imgs} {n : Nat}
    (noneAt : ∀ k, k < n → ∀ v : CardSt (real := real) R lb imgs,
      RunG (UserCycle real invF) k s.1 v.1 →
      blTarget (userCallView v.1).toCallView = none)
    (r : RunS (StepWithCallsW cardStep cardProj Terminal calls) n s t) :
    RunG (UserCycle real invF) n s.1 t.1 := by
  induction r with
  | zero => exact .zero _
  | @succ m s u t step _ ih =>
    have h : cardStep s u := by
      rcases step with h | ⟨v, _, ⟨_, _, eq, -⟩, -⟩
      · exact h.1
      · have hn : blTarget (cardProj s).toCallView = none := noneAt 0 (by omega) s (.zero _)
        rw [hn] at eq
        cases eq
    refine .succ h (ih ?_)
    intro k hk v run
    have r' := runG_append (RunG.succ (show UserCycle real invF s.1 u.1 from h) (.zero _)) run
    rw [Nat.add_comm] at r'
    exact noneAt _ (by omega) v r'

theorem splitRun {S : Type} {step : S → S → Prop} {a b : Nat} {s t : S}
    (r : RunS step (a + b) s t) : ∃ u, RunS step a s u ∧ RunS step b u t := by
  induction a generalizing s with
  | zero => exact ⟨s, .zero _, by simpa using r⟩
  | succ a ih =>
    rw [Nat.succ_add] at r
    cases r with
    | succ h r =>
      obtain ⟨u, p, q⟩ := ih r
      exact ⟨u, .succ h p, q⟩

end IsaWitness.Release.Function.IsCanonical.Card
