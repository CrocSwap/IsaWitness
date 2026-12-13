/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Closure.UserOnly.Primitives.Defs
import IsaWitness.ModelIface.Core.P.Model.Closure.UserOnly.Primitives.Defs
public import IsaWitness.ModelIface.Core.P.Model.Closure.UserOnly.Contracts

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Kit.Closure.UserOnly
set_option autoImplicit false

theorem pureUser {α : Type} (value : α) : UserOnly (pure value) :=
  (userOnly_iff _).2 (pureRuns _ (fun _ _ => trivial))

theorem bindUser {α β : Type} {action : SailM α} {next : α → SailM β}
    (first : UserOnly action) (rest : ∀ a, UserOnly (next a)) : UserOnly (action >>= next) :=
  (userOnly_iff _).2 (bindRuns ((userOnly_iff _).1 first) (fun a => (userOnly_iff _).1 (rest a)))

theorem throwUser {α : Type} (reason : exception) :
    UserOnly (EStateM.throw (.User reason) : SailM α) :=
  (userOnly_iff _).2 (throwRuns _ (fun _ _ => trivial))

theorem readUser {α : Type} (reg : RegisterRef Regs α) : UserOnly (readReg reg : SailM α) :=
  (userOnly_iff _).2 (readRuns _ (fun _ _ => trivial))

theorem writeUser {α : Type} (reg : RegisterRef Regs α) (value : α) :
    UserOnly (writeReg reg value : SailM PUnit) :=
  (userOnly_iff _).2 (writeRuns _ _ (fun _ _ => trivial))

theorem chooseAtUser (q : Primitive) (label : ChoiceLabel) :
    UserOnly (PreSail.chooseAt q label : SailM q.reflect) :=
  ofAlwaysOk (fun _ => ⟨_, _, rfl⟩)

theorem occLabelUser (site : Nat) : UserOnly (occLabel site : SailM ChoiceLabel) :=
  ofAlwaysOk (fun _ => ⟨_, _, rfl⟩)

theorem logEventUser (event : Event) : UserOnly (PreSail.logEvent event : SailM Unit) :=
  ofAlwaysOk (fun _ => ⟨_, _, rfl⟩)

theorem writeByteUser (address : Nat) (value : BitVec 8) :
    UserOnly (PreSail.writeByte address value : SailM PUnit) :=
  ofAlwaysOk (fun _ => ⟨_, _, rfl⟩)

theorem iteUser {α : Type} {p : Prop} {inst : Decidable p} {yes no : SailM α}
    (left : p → UserOnly yes) (right : ¬ p → UserOnly no) :
    UserOnly (@ite _ p inst yes no) := by
  cases inst with
  | isTrue h => simpa only [ite_eq_left h] using left h
  | isFalse h => simpa only [ite_eq_right h] using right h

theorem diteUser {α : Type} {p : Prop} {inst : Decidable p} {yes : p → SailM α} {no : ¬ p → SailM α}
    (left : ∀ h, UserOnly (yes h)) (right : ∀ h, UserOnly (no h)) :
    UserOnly (@dite _ p inst yes no) := by
  cases inst with
  | isTrue h => simpa only [dite_eq_left h] using left h
  | isFalse h => simpa only [dite_eq_right h] using right h

theorem assertUser (guard : Bool) (message : String) (holds : guard = true) :
    UserOnly (ArmFull.assert guard message) :=
  (userOnly_iff _).2 (assertRuns _ _ (fun _ _ => ⟨holds, trivial⟩))

theorem pickUser {α : Type} (label : ChoiceLabel) (values : List α) (nonempty : values ≠ []) :
    UserOnly (PreSail.internal_pick_at label values : SailM α) := by
  cases values with
  | nil => exact False.elim (nonempty rfl)
  | cons head tail =>
    show UserOnly (PreSail.chooseAt (.fin tail.length) label >>= fun i =>
        pure ((head :: tail).get i))
    exact bindUser (chooseAtUser _ _) fun _ => pureUser _

theorem rangeUser (label : ChoiceLabel) (lower upper : Int) (ordered : lower ≤ upper) :
    UserOnly (PreSail.undefined_range_at label lower upper : SailM Int) := by
  unfold PreSail.undefined_range_at
  simp only [ite_eq_left ordered]
  exact bindUser (chooseAtUser _ _) fun _ => pureUser _

theorem sqrtUser {real : Type} [SailReal real] (x : real) (exactResult : (SailReal.sqrt? x).isSome)
    :
    UserOnly (ArmFull.sqrt_real x : SailM real) := by
  cases result : SailReal.sqrt? x with
  | none => simp only [result, Option.isSome_none, Bool.false_eq_true] at exactResult
  | some y => simpa only [ArmFull.sqrt_real, result] using pureUser y

theorem catchUser {α : Type} {action : SailM α} {handler : exception → SailM α}
    (first : UserOnly action) (rest : ∀ reason, UserOnly (handler reason)) :
    UserOnly (sailTryCatch action handler) :=
  (userOnly_iff _).2 (catchRuns _ _ ((userOnly_iff _).1 first) fun reason =>
      (userOnly_iff _).1 (rest reason))

theorem forMUser {α : Type} (xs : List α) (body : α → SailM PUnit)
    (safe : ∀ x, UserOnly (body x)) : UserOnly (List.forM xs body) := by
  induction xs with
  | nil => exact pureUser _
  | cons a rest ih => exact bindUser (safe a) fun _ => ih

theorem readByteBacked (address : Nat) (state : St) (value : BitVec 8)
    (backed : state.mem.get? address = some value) :
    (PreSail.readByte address : SailM (BitVec 8)) state = .ok value state := by
  simp only [PreSail.readByte, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      backed]
  rfl

theorem readBytesBacked (size address : Nat) (state : St) (backed : ReadBacked size address state) :
    ∃ value, (PreSail.readBytes size address : SailM (BitVec (8 * size) × Option Bool)) state =
      .ok value state := by
  induction size generalizing address with
  | zero => exact ⟨_, rfl⟩
  | succ size ih =>
    obtain ⟨byte, existsByte⟩ := backed 0 (by omega)
    have before : state.mem.get? address = some byte := by
        simpa only [Nat.add_zero] using existsByte
    have first := readByteBacked address state byte before
    cases size with
    | zero =>
      rw [PreSail.readBytes.eq_2]
      simp only [bind, EStateM.bind, first]
      exact ⟨_, rfl⟩
    | succ size =>
      have remaining : ReadBacked (size + 1) (address + 1) state := by
        intro i bound
        obtain ⟨b, hb⟩ := backed (i + 1) (by omega)
        exact ⟨b, by simpa only [Nat.add_assoc, Nat.add_comm 1 i] using hb⟩
      obtain ⟨bytes, rest⟩ := ih (address + 1) remaining
      simp only [PreSail.readBytes.eq_3, bind, EStateM.bind, first, rest]
      exact ⟨_, rfl⟩

end IsaWitness.Std.Kit.Closure.UserOnly
end
