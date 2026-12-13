/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Debug.Defs.Off.Base
import IsaWitness.ModelIface.Arch.Debug.Defs.Off.Base
public import IsaWitness.ModelIface.Arch.Debug.Internal.OffStmt
public import IsaWitness.ModelIface.Core.Tools.FootprintFrame

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# Debug/profiling off: shared pieces for the per-hook proofs

* Interface contracts for the Off queries, stated at any state `Same` as the one the `Off` fact is
about (a hook
  may draw before it queries; draws move only the choice counters). CORE: each is `Answers` applied.
* `off_quiet hr` closes `Quiet x s v` from a run equation `hr : x s = .ok v t` whose final state is
explicit:
  memory, tags and events by `rfl`, `choiceState` by `rfl` or the generated Choice.Kept lemmas,
  registers by
  `footprint_frame`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive (Same)

namespace IsaWitness.Std.Debug.Off

-- CORE: an `Answers` fact is a 3-field interface contract at every `Same` state.
theorem answers_at {α : Type} {q : SailM α} {s t : State} {v : α} (h : Answers q s v) (hs : Same s
    t) :
    ∃ u, q t = .ok v u ∧ u.regs = t.regs ∧ u.mem = t.mem ∧ u.events = t.events := by
  obtain ⟨u, hr, h1, h2, _, h4⟩ := h t hs
  exact ⟨u, hr, h1, h2, h4⟩

theorem spe_contract (s t : State) (h : Answers (StatisticalProfilingEnabled ()) s false) (hs : Same
    s t) :
    ∃ u, StatisticalProfilingEnabled () t = .ok false u ∧ u.regs = t.regs ∧ u.mem = t.mem ∧ u.events
        = t.events :=
  answers_at h hs

theorem brbe_contract (el : BitVec 2) (s t : State) (h : Answers (BranchRecordAllowed el) s false)
    (hs : Same s t) :
    ∃ u, BranchRecordAllowed el t = .ok false u ∧ u.regs = t.regs ∧ u.mem = t.mem ∧ u.events =
        t.events :=
  answers_at h hs

theorem edeccr_contract (s t : State) (h : Answers (EDECCR_read ()) s 0#32) (hs : Same s t) :
    ∃ u, EDECCR_read () t = .ok 0#32 u ∧ u.regs = t.regs ∧ u.mem = t.mem ∧ u.events = t.events :=
  answers_at h hs

/-- Register-fact normal form: register references to bank / field lookups (the form drive specs
  use). -/
macro "off_facts " hs:ident* : tactic =>
    `(tactic| simp only [Sail.ConcurrencyInterfaceV1.RegisterRef.get, ArmFull.Regs.ref_BitVec_1,
    ArmFull.Regs.ref_BitVec_128, ArmFull.Regs.ref_BitVec_16, ArmFull.Regs.ref_BitVec_2,
    ArmFull.Regs.ref_BitVec_32, ArmFull.Regs.ref_BitVec_4, ArmFull.Regs.ref_BitVec_56,
    ArmFull.Regs.ref_BitVec_64, ArmFull.Regs.ref_BitVec_8, ArmFull.Regs.ref_Bool,
    ArmFull.Regs.ref_gpr, ArmFull.Regs.ref_Int, ArmFull.Regs.ref_Option_InterruptID,
    ArmFull.Regs.ref_Signal, ArmFull.Regs.ref_Vector_BitVec_32_16,
    ArmFull.Regs.ref_Vector_BitVec_32_31, ArmFull.Regs.ref_Vector_BitVec_32_4,
    ArmFull.Regs.ref_Vector_BitVec_64_16, ArmFull.Regs.ref_Vector_BitVec_64_32,
    ArmFull.Regs.ref_Vector_BitVec_64_4, ArmFull.Regs.ref_Vector_BitVec_64_64,
    ArmFull.Regs.ref_Vector_BitVec_64_7, ArmFull.Regs.ref_Vector_Bool_32, 
  _get_PMCR_EL0_Type_E, _get_MDCR_EL2_Type_HPME] at $hs*)

-- CORE: the tags of a query's result at a `Same` state (contract-routed specs keep the callee's
-- result state).
theorem answers_tags_at {α : Type} {q : SailM α} {s t : State} {v : α} (h : Answers q s v) (hs :
    Same s t) :
    (IsaWitness.Std.Kit.Pilot.Contract.resultState (q t)).tags = t.tags := by
  obtain ⟨u, hr, _, _, h3, _⟩ := h t hs
  simpa [hr, IsaWitness.Std.Kit.Pilot.Contract.resultState] using h3

/-- `choiceState` of a run from the generated Choice.Kept lemma (`CsAuto.f args`). -/
theorem cs_of_run {α : Type} {x : SailM α} (hk : IsaWitness.Std.Kit.Closure.CS.CsKeep x) {s t :
    State} {v : α}
    (hr : x s = .ok v t) : t.choiceState = s.choiceState := by
  have := (IsaWitness.Std.Kit.Closure.CS.csKeep_iff x).1 hk s
  simpa [hr, IsaWitness.Std.Kit.Closure.CS.fin] using this

/-- Reduce `Quiet x s v` given `hr : x s = .ok v t` with an explicit final state. `keep` is the
generated
`CsAuto.f args : CsKeep (f args)` (for `choiceState`); memory / events / tags close by `rfl`;
registers only by
`footprint_frame` (a write outside the footprint is an error there, never a `rfl` attempt). A run
equation that branches on the arguments is split first (`split at hr`), so each case has
an explicit final state. A conjunct that stays open (tags of a contract-routed state) is left to the
caller. -/
macro "off_quiet " hr:ident " keep " k:term : tactic => `(tactic|
  ((repeat' (split at $hr:ident)) <;>
    (refine ⟨_, $hr, ?_, ?_, ?_, cs_of_run $k $hr, by footprint_frame⟩ <;> try rfl)))

-- CORE: bit reads of a zero register (catch / trap control words that the `Off` facts pin to zero).
-- `join1 [b]` has
-- a type that depends on its list, so it is removed first (`join1_single`) and the bit read is
-- rewritten after.
@[simp] theorem access_zero {w : Nat} (i : Nat) : Sail.BitVec.access (0#w) i = 0#1 := by
  unfold Sail.BitVec.access
  by_cases h : i < w
  · simp [h]
  · simp [h]

-- CORE: an `if` compared with a constant (a branch-computed level against an EL literal) splits
-- into its branches,
-- so a comparison neither branch can meet refutes the path.
theorem ite_eq_iff_or {α : Sort _} {c : Prop} [Decidable c] {a b d : α} :
    (if c then a else b) = d ↔ (c ∧ a = d) ∨ (¬c ∧ b = d) := by
  by_cases h : c <;> simp [h]

theorem join1_single (b : BitVec 1) : Sail.BitVec.join1 [b] = b := by
  revert b; decide

-- CORE: `Quiet` over a decision tree. `QR P r v`: the result `r` is `.ok v t` with `P t`; it
-- descends through
-- `ite` / `dite` branch by branch, so a run equation `x s = T` with a branching tree `T` is closed
-- leaf by leaf.
theorem qr_ok {α : Type} {P : State → Prop} {v : α} {t : State} (h : P t) : QR P (.ok v t) v := ⟨t,
    rfl, h⟩

theorem qr_ite {α : Type} {P : State → Prop} {c : Prop} [Decidable c] {a b : EStateM.Result _ State
    α} {v : α}
    (ha : c → QR P a v) (hb : ¬c → QR P b v) : QR P (if c then a else b) v := by
  by_cases h : c
  · rw [if_pos h]; exact ha h
  · rw [if_neg h]; exact hb h

theorem qr_dite {α : Type} {P : State → Prop} {c : Prop} [Decidable c] {a : c → EStateM.Result _
    State α}
    {b : ¬c → EStateM.Result _ State α} {v : α} (ha : ∀ h, QR P (a h) v) (hb : ∀ h, QR P (b h) v) :
    QR P (dite c a b) v := by
  by_cases h : c
  · rw [dif_pos h]; exact ha h
  · rw [dif_neg h]; exact hb h

/-- A successful leaf whose final state branches (`.ok v (dite c a b)`): split the state. -/
theorem qr_ok_dite {α : Type} {P : State → Prop} {c : Prop} [Decidable c] {a : c → State} {b : ¬c →
    State} {v : α}
    (ha : ∀ h, QR P (.ok v (a h)) v) (hb : ∀ h, QR P (.ok v (b h)) v) :
    QR P (EStateM.Result.ok (ε := Sail.Error ArmFull.exception) v (dite c a b)) v := by
  by_cases h : c
  · rw [dif_pos h]; exact ha h
  · rw [dif_neg h]; exact hb h

theorem qr_ok_ite {α : Type} {P : State → Prop} {c : Prop} [Decidable c] {a b : State} {v : α}
    (ha : c → QR P (.ok v a) v) (hb : ¬c → QR P (.ok v b) v) :
    QR P (EStateM.Result.ok (ε := Sail.Error ArmFull.exception) v (if c then a else b)) v := by
  by_cases h : c
  · rw [if_pos h]; exact ha h
  · rw [if_neg h]; exact hb h

theorem qre_ok {β : Type} {K : β → State → Prop} {b : β} {t : State} (h : K b t) : QRE K (.ok b t)
    := ⟨b, t, rfl, h⟩

theorem qre_ite {β : Type} {K : β → State → Prop} {c : Prop} [Decidable c] {a b : EStateM.Result _
    State β}
    (ha : c → QRE K a) (hb : ¬c → QRE K b) : QRE K (if c then a else b) := by
  by_cases h : c
  · rw [if_pos h]; exact ha h
  · rw [if_neg h]; exact hb h

theorem qre_dite {β : Type} {K : β → State → Prop} {c : Prop} [Decidable c] {a : c → EStateM.Result
    _ State β}
    {b : ¬c → EStateM.Result _ State β} (ha : ∀ h, QRE K (a h)) (hb : ∀ h, QRE K (b h)) : QRE K
        (dite c a b) := by
  by_cases h : c
  · rw [dif_pos h]; exact ha h
  · rw [dif_neg h]; exact hb h

theorem qr_resume {α β : Type} {P : State → Prop} {v : α} {k : β → SailM α}
    {r : EStateM.Result (Sail.Error ArmFull.exception) State β} (h : QRE (fun b t => QR P (k b t) v)
        r) :
    QR P (IsaWitness.Std.Kit.StepRuntime.resume k r) v := by
  obtain ⟨b, t, rfl, h⟩ := h
  exact h

theorem qre_resume {β γ : Type} {K : γ → State → Prop} {k : β → SailM γ}
    {r : EStateM.Result (Sail.Error ArmFull.exception) State β} (h : QRE (fun b t => QRE K (k b t))
        r) :
    QRE K (IsaWitness.Std.Kit.StepRuntime.resume k r) := by
  obtain ⟨b, t, rfl, h⟩ := h
  exact h

-- CORE
theorem qre_mono {β : Type} {K K' : β → State → Prop} {r : EStateM.Result (Sail.Error
    ArmFull.exception) State β}
    (h : QRE K r) (hk : ∀ b t, K b t → K' b t) : QRE K' r := by
  obtain ⟨b, t, rfl, h⟩ := h
  exact ⟨b, t, rfl, hk b t h⟩

-- CORE: `qre_resume` with the continuation typed as a plain `EStateM` (matches drive output
-- reducibly).
theorem qre_resume_e {β γ : Type} {K : γ → State → Prop}
    {k : β → EStateM (Sail.Error ArmFull.exception) State γ}
    {r : EStateM.Result (Sail.Error ArmFull.exception) State β} (h : QRE (fun b t => QRE K (k b t))
        r) :
    QRE K (IsaWitness.Std.Kit.StepRuntime.resume k r) := by
  obtain ⟨b, t, rfl, h⟩ := h
  exact h

theorem quiet_of_qr {α : Type} {x : SailM α} {s : State} {v : α} {T : EStateM.Result _ State α} (hr
    : x s = T)
    (hk : IsaWitness.Std.Kit.Closure.CS.CsKeep x) (h : QR (QuietAt s) T v) : Quiet x s v := by
  obtain ⟨t, ht, h1, h2, h3, h5⟩ := h
  exact ⟨t, hr.trans ht, h1, h2, h3, cs_of_run hk (hr.trans ht), h5⟩

/-- Close `Quiet x s v` from a run equation `hr : x s = T` whose tree `T` branches: walk `ite` /
`dite` and
`resume` (through `QRE`, the intermediate result with an unknown value), close
`.ok` leaves by `rfl` conjuncts and `footprint_frame`, and refute infeasible paths from the branch
conditions and the
facts in context (`simp_all`). Leaves that stay open are left to the caller. -/
macro "off_quiet_tree " hr:ident " keep " k:term : tactic => `(tactic|
  (refine quiet_of_qr $hr $k ?_
   repeat' (first | (apply qr_dite <;> intro _) | (apply qr_ite <;> intro _)
                  | (apply qr_ok_dite <;> intro _) | (apply qr_ok_ite <;> intro _)
                  | apply qr_resume | apply qre_resume
                  | (apply qre_dite <;> intro _) | (apply qre_ite <;> intro _)
                  | (apply qre_ok; try dsimp only))
   all_goals first
     | (apply qr_ok
        refine ⟨?_, ?_, ?_, ?_⟩ <;> first | footprint_frame | ((repeat' split) <;> footprint_frame))
     | (exfalso; clear $hr; (try simp only [join1_single, access_zero] at *);
          first | (simp_all; done) | (simp_all [ite_eq_iff_or]; done))
     | skip))

/-- `SecurityEncodingValid` on the register file (FEAT_RME is index 232, FEAT_SEL2 117, AArch64 /
  AArch32 EL3 7 / 3). -/
theorem sec_bits (s : State) (h : SecurityEncodingValid s.regs) :
    s.regs.FeatureImpl[232] = true →
      (Sail.BitVec.extractLsb (s.regs.bank_BitVec_64 Bank_BitVec_64.SCR_EL3) 62 62 +++
          (if (!(s.regs.FeatureImpl[7] || s.regs.FeatureImpl[3])) = true then 0#1
           else if (s.regs.FeatureImpl[232] && !s.regs.FeatureImpl[117]) = true then 1#1
           else Sail.BitVec.extractLsb (s.regs.bank_BitVec_64 Bank_BitVec_64.SCR_EL3) 0 0)) = 1#2 ∨
      (Sail.BitVec.extractLsb (s.regs.bank_BitVec_64 Bank_BitVec_64.SCR_EL3) 62 62 +++
          (if (!(s.regs.FeatureImpl[7] || s.regs.FeatureImpl[3])) = true then 0#1
           else if (s.regs.FeatureImpl[232] && !s.regs.FeatureImpl[117]) = true then 1#1
           else Sail.BitVec.extractLsb (s.regs.bank_BitVec_64 Bank_BitVec_64.SCR_EL3) 0 0)) = 3#2 ∨
      ((Sail.BitVec.extractLsb (s.regs.bank_BitVec_64 Bank_BitVec_64.SCR_EL3) 62 62 +++
          (if (!(s.regs.FeatureImpl[7] || s.regs.FeatureImpl[3])) = true then 0#1
           else if (s.regs.FeatureImpl[232] && !s.regs.FeatureImpl[117]) = true then 1#1
           else Sail.BitVec.extractLsb (s.regs.bank_BitVec_64 Bank_BitVec_64.SCR_EL3) 0 0)) = 0#2 ∧
                  s.regs.FeatureImpl[117] = true) := h

end IsaWitness.Std.Debug.Off
