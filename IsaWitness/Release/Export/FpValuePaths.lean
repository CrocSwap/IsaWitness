/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export.InstructionFacts.Kit.Raises.Facts
public import IsaWitness.ModelIface.Core.Export.RationalReal

/-! What a floating-point program of the Arm model returns, on every path that the model leaves open. The files FpValue... say which VALUE comes out;
FpProgram, FpLower and CheckedFpCompare say how a run can end. -/
@[expose] public section
namespace IsaWitness.Release.Export.FpValue
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
/-- `EveryPath m P`: on EVERY path of `m` (every answer to "is alternate FP there", every answer to a
control query, every value of every undefined draw) the program does not raise, no floating-point
exception that it signals is enabled as a trap, and its result satisfies `P`. Which status flags (FPSR)
are set is not spoken about. -/
def EveryPath {α : Type} : Effects α → (α → Prop) → Prop
  | .pure a, P => P a
  | .alternate next, P => ∀ b, EveryPath (next b) P
  | .query _ next, P => ∀ b, EveryPath (next b) P
  | .ufc next, P => EveryPath next P
  | .tinyRound _ next, P => EveryPath next P
  | .bump _ next, P => EveryPath next P
  | .choose _ _ _ _ next, P => ∀ x, EveryPath (next x) P
  | .fpException e f next, P => trapEnabled e f = false ∧ EveryPath next P
  | .raise _, _ => False

theorem everyPath_pure {α} (a : α) (P : α → Prop) : EveryPath (pure a : Effects α) P ↔ P a := Iff.rfl
theorem everyPath_bind {α β : Type} (m : Effects α) (k : α → Effects β) (P : β → Prop) :
    EveryPath (m >>= k) P ↔ EveryPath m (fun a => EveryPath (k a) P) := by
  induction m with
  | pure a => exact Iff.rfl
  | alternate next ih => exact forall_congr' fun b => ih b
  | query q next ih => exact forall_congr' fun b => ih b
  | ufc next ih => exact ih
  | tinyRound f next ih => exact ih
  | bump site next ih => exact ih
  | choose site g h r next ih => exact forall_congr' fun b => ih b
  | fpException e f next ih => exact and_congr Iff.rfl ih
  | raise e => exact Iff.rfl

theorem everyPath_map {α β : Type} (f : α → β) (m : Effects α) (P : β → Prop) :
    EveryPath (f <$> m) P ↔ EveryPath m (fun a => P (f a)) := by
  rw [show f <$> m = m >>= fun a => pure (f a) from rfl, everyPath_bind]; exact Iff.rfl

theorem EveryPath.mono {α : Type} {m : Effects α} {P Q : α → Prop} (h : EveryPath m P)
    (w : ∀ a, P a → Q a) : EveryPath m Q := by
  induction m with
  | pure a => exact w a h
  | alternate next ih => exact fun b => ih b (h b)
  | query q next ih => exact fun b => ih b (h b)
  | ufc next ih => exact ih h
  | tinyRound f next ih => exact ih h
  | bump site next ih => exact ih h
  | choose site g p r next ih => exact fun b => ih b (h b)
  | fpException e f next ih => exact ⟨h.1, ih h.2⟩
  | raise e => exact h

theorem everyPath_sample {α} (site) (g : IsaWitness.Std.Undef α) (h) (r) (P : α → Prop) :
    EveryPath (Effects.sample site g h r) P ↔ ∀ x, P x := Iff.rfl

/-- The same for the undefined draw of an `FPType` (its type is written in another way in the model). -/
theorem everyPath_sampleTy (site) (h) (r) (P : ArmFull.FPType → Prop) :
    EveryPath (Effects.sample site (IsaWitness.Std.Undef.model .«FPType») h r : Effects ArmFull.FPType) P
      ↔ ∀ x, P x := Iff.rfl

theorem everyPath_alt (P : Bool → Prop) : EveryPath Effects.alternateFP P ↔ ∀ x, P x := Iff.rfl
theorem fpcr0_clear : Sail.BitVec.updateSubrange (0#64) 26 26 0#1 = 0#64 := rfl
theorem fpcr0_FZ : ArmFull.Functions._get_FPCRType_FZ 0#64 = 0#1 := rfl
theorem fpcr0_FIZ : ArmFull.Functions._get_FPCRType_FIZ 0#64 = 0#1 := rfl
theorem fpcr0_AH : ArmFull.Functions._get_FPCRType_AH 0#64 = 0#1 := rfl
theorem bit01 : ((0#1 : BitVec 1) == 1#1) = false := rfl
example : IsaWitness.Forms.Impl.Forms.ScalarFP.rounding 0#64 = .FPRounding_TIEEVEN := rfl

end IsaWitness.Release.Export.FpValue
end
