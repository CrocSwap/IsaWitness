/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Grades.Lift

/-!
# CT0 Non-Vacuity Witnesses (D1634, Deliverable 1)

Two concrete witnesses over `IsaWitness.Std.State` (zero `sorry`, zero `axiom`,
zero `ArmFull` opens):
1. **Clean witness (`ct0_clean_witness`)**: a single-cycle transition that
   advances PC by 4 and emits a `memWrite` event at fixed address `0x1000`
   carrying a secret byte payload from `pa = 0x2000`. Because `gradeEraseValue`
   erases the store payload, `TwoRunStep` holds and `ct0_of_twoRunStep` yields
   `CT0`.
2. **Leaky witness (`ct0_leaky_witness`)**: a single-cycle branch whose next PC
   depends on the secret byte at `pa = 0x2000`. Proves `¬ CT0` on concrete
   low-equivalent states `s₁, s₂` differing only at `pa = 0x2000`.
-/
public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std
namespace IsaWitness.Std.Grades.Witnesses
set_option autoImplicit false

/-- Concrete policy: all addresses except `0x2000` are public; registers agree
    on PC (via `LowEq`). -/
def ct0TestPolicy : SecPolicy :=
  { pubMem := fun pa => pa ≠ 0x2000
  , pubRegEq := fun _ _ => True }

/-- Clean step: advances PC by 4 and appends a `memWrite` at fixed PA `0x1000`
    whose payload is the secret byte at `0x2000` (parametrized by any write
    access kind `k` and tag `tg`). -/
def stepClean (mkEv : Option (BitVec 8) → Event) (s t : State) : Prop :=
  t = { s with
        regs := { s.regs with _PC := s.regs._PC + 4#64 }
      , events := s.events.push (mkEv (s.mem.get? 0x2000)) }

private theorem eventDelta_push (s : State) (e : Event) :
    gradeEventDelta s { s with regs := { s.regs with _PC := s.regs._PC + 4#64 }
                             , events := s.events.push e } = [e] := by
  unfold gradeEventDelta
  simp [Array.toList_extract]

/-- Clean witness: `TwoRunStep` holds for `stepClean` whenever `mkEv` writes
    payload into an erased slot (such as `Event.memWrite 0x1000 1 (some 0x1000) k · false`). -/
theorem ct0_clean_twoRun (mkEv : Option (BitVec 8) → Event)
    (herase : ∀ v₁ v₂, gradeEraseValue (mkEv v₁) = gradeEraseValue (mkEv v₂)) :
    TwoRunStep (stepClean mkEv) ct0TestPolicy (fun _ => True) := by
  intro s₁ s₂ t₁ t₂ _ _ hlow hs₁ hs₂
  subst hs₁; subst hs₂
  refine ⟨?_, ?_, trivial, trivial⟩
  · unfold gradeCycleObs
    rw [eventDelta_push, eventDelta_push, hlow.1]
    simp only [List.map_cons, List.map_nil]
    exact congrArg (fun e => (s₂.regs._PC, [e])) (herase _ _)
  · refine ⟨by simp [hlow.1], trivial, fun pa hpa => hlow.2.2 pa hpa⟩

/-- **Clean CT0 witness**: `stepClean` satisfies `CT0` via `ct0_of_twoRunStep`. -/
theorem ct0_clean_witness (mkEv : Option (BitVec 8) → Event)
    (herase : ∀ v₁ v₂, gradeEraseValue (mkEv v₁) = gradeEraseValue (mkEv v₂)) :
    CT0 (stepClean mkEv) ct0TestPolicy (fun _ => True) :=
  ct0_of_twoRunStep (ct0_clean_twoRun mkEv herase)

/-- Leaky step: branches to `PC + 4` if secret byte at `0x2000` is `some 0#8`,
    else `PC + 8`. -/
def stepLeaky (s t : State) : Prop :=
  let delta : BitVec 64 := if s.mem.get? 0x2000 = some 0#8 then 4#64 else 8#64
  t = { s with regs := { s.regs with _PC := s.regs._PC + delta } }

/-- **Leaky CT0 witness**: `stepLeaky` violates `CT0` on concrete `LowEq` states
    differing only at secret address `0x2000` (for any base `State`). -/
theorem ct0_leaky_witness (s₀ : State) :
    ¬ CT0 stepLeaky ct0TestPolicy (fun _ => True) := by
  intro hct
  let s₁ : State := { s₀ with mem := s₀.mem.insert 0x2000 0#8 }
  let s₂ : State := { s₀ with mem := s₀.mem.insert 0x2000 1#8 }
  let t₁ : State := { s₁ with regs := { s₁.regs with _PC := s₁.regs._PC + 4#64 } }
  let t₂ : State := { s₂ with regs := { s₂.regs with _PC := s₂.regs._PC + 8#64 } }
  let u₁ : State := { t₁ with regs := { t₁.regs with _PC := t₁.regs._PC + 4#64 } }
  let u₂ : State := { t₂ with regs := { t₂.regs with _PC := t₂.regs._PC + 8#64 } }
  have hlow : LowEq ct0TestPolicy s₁ s₂ := by
    refine ⟨rfl, trivial, fun pa hpa => ?_⟩
    simp only [ct0TestPolicy] at hpa
    simp [s₁, s₂, Std.ExtHashMap.getElem?_insert, Ne.symm hpa]
  have hs₁ : stepLeaky s₁ t₁ := by simp [stepLeaky, s₁, t₁]
  have hs₂ : stepLeaky s₂ t₂ := by simp [stepLeaky, s₂, t₂]
  have ht₁ : stepLeaky t₁ u₁ := by simp [stepLeaky, s₁, t₁, u₁]
  have ht₂ : stepLeaky t₂ u₂ := by simp [stepLeaky, s₂, t₂, u₂]
  have hr₁ : RunN stepLeaky 2 s₁ u₁ [gradeCycleObs s₁ t₁, gradeCycleObs t₁ u₁] :=
    RunN.succ hs₁ (RunN.succ ht₁ (RunN.zero u₁))
  have hr₂ : RunN stepLeaky 2 s₂ u₂ [gradeCycleObs s₂ t₂, gradeCycleObs t₂ u₂] :=
    RunN.succ hs₂ (RunN.succ ht₂ (RunN.zero u₂))
  have heq := hct 2 s₁ s₂ u₁ u₂ _ _ trivial trivial hlow hr₁ hr₂
  have h2 : (gradeCycleObs t₁ u₁).1 = (gradeCycleObs t₂ u₂).1 := by
    injection heq with _ htail
    injection htail with hhead _
    exact congrArg Prod.fst hhead
  simp only [gradeCycleObs, t₁, t₂, s₁, s₂] at h2
  have h48 : (4#64 : BitVec 64) = 8#64 := by
    have := congrArg (fun x => x - s₀.regs._PC) h2
    simp at this
  exact absurd h48 (by decide)

end IsaWitness.Std.Grades.Witnesses
