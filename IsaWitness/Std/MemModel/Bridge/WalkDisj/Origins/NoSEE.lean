/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.OrigS

@[expose] public noncomputable section
/-!
# D2758: `NoSEE` leaf rules and `EL0.ClosedCore NoSEE`
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.MemModel.Bridge

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
set_option autoImplicit false

theorem nosee_pure {α : Type} (a : α) : NoSEE (pure a : M α) :=
  nosee_of_ok (fun u => ⟨a, u, rfl⟩)

theorem nosee_readReg {α : Type} (r : RegisterRef ArmFull.Regs α) :
    NoSEE (PreSail.readReg r : M α) :=
  nosee_of_ok (fun u => ⟨r.get u.regs, u, rfl⟩)

theorem nosee_writeReg {α : Type} (r : RegisterRef ArmFull.Regs α) (v : α) :
    NoSEE (PreSail.writeReg r v : M Unit) :=
  nosee_of_ok (fun u => ⟨(), {u with regs := r.set v u.regs}, rfl⟩)

theorem nosee_occ (l : Nat) : NoSEE (PreSail.occLabel l : M ChoiceLabel) :=
  nosee_of_ok (fun _ => ⟨_, _, rfl⟩)

theorem nosee_chooseAt (q : Sail.Primitive) (l : ChoiceLabel) :
    NoSEE (PreSail.chooseAt q l : M q.reflect) :=
  nosee_of_ok (fun _ => ⟨_, _, rfl⟩)

theorem nosee_choose (q : Sail.Primitive) : NoSEE (PreSail.choose q : M q.reflect) :=
  nosee_of_ok (fun _ => ⟨_, _, rfl⟩)

theorem nosee_log (e : Sail.ConcurrencyInterfaceV1.Event) : NoSEE (PreSail.logEvent e : M Unit) :=
  nosee_of_ok (fun u => ⟨(), {u with events := u.events.push e}, rfl⟩)

private theorem nosee_readByte (a : Nat) :
    NoSEE (PreSail.readByte (ue := ArmFull.exception) a : M (BitVec 8)) := by
  intro u e t h
  unfold PreSail.readByte at h
  simp only [Bind.bind, EStateM.bind, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get] at h
  cases hg : u.mem[a]? with
  | some b => simp [hg, Pure.pure, EStateM.pure] at h
  | none => simp [hg, throw, MonadExcept.throw, MonadExceptOf.throw, EStateM.throw] at h; rcases h with ⟨rfl, _⟩; rfl

private theorem nosee_readBytes (n a : Nat) :
    NoSEE (PreSail.readBytes (ue := ArmFull.exception) n a : M (BitVec (8 * n) × Option Bool)) := by
  induction n generalizing a with
  | zero => exact nosee_pure _
  | succ k ih =>
    cases k with
    | zero =>
      unfold PreSail.readBytes
      exact nosee_bind _ _ (nosee_readByte a) (fun _ => nosee_pure _)
    | succ m =>
      unfold PreSail.readBytes
      exact nosee_bind _ _ (nosee_readByte a) (fun _ =>
        nosee_bind _ _ (ih (a + 1)) (fun _ => nosee_pure _))

theorem nosee_memRead {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    NoSEE (PreSail.sail_mem_read req : M _) := by
  unfold PreSail.sail_mem_read
  exact nosee_bind _ _ (nosee_log _) (fun _ =>
    nosee_bind _ _ (nosee_readBytes n req.pa.toNat) (fun _ => nosee_pure _))

private theorem nosee_writeByte (a : Nat) (b : BitVec 8) :
    NoSEE (PreSail.writeByte a b : M Unit) :=
  nosee_of_ok (fun _ => ⟨(), _, rfl⟩)

private theorem nosee_forM {α : Type} (l : List α) (f : α → M Unit) (hf : ∀ x, NoSEE (f x)) :
    NoSEE (List.forM l f) := by
  induction l with
  | nil => exact nosee_pure ()
  | cons x xs ih => exact nosee_bind _ _ (hf x) (fun _ => ih)

theorem nosee_memWrite {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_write_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    NoSEE (PreSail.sail_mem_write req : M _) := by
  unfold PreSail.sail_mem_write
  refine nosee_bind _ _ (nosee_log _) (fun _ => ?_)
  cases req.value with
  | none => exact nosee_bind _ _ (nosee_pure true) (fun _ => nosee_pure _)
  | some v =>
    refine nosee_bind _ _ ?_ (fun _ => nosee_pure _)
    unfold PreSail.writeBytes
    exact nosee_bind _ _ (nosee_forM _ _ (fun x => nosee_writeByte x.1 x.2)) (fun _ => nosee_pure true)

theorem nosee_tryCatch {α : Type} (p : M α) (h : Sail.Error ArmFull.exception → M α)
    (hp : NoSEE p) (hh : ∀ e, EL0.seeErr e = false → NoSEE (h e)) :
    NoSEE (EStateM.tryCatch p h) := by
  intro u e t herr
  unfold EStateM.tryCatch at herr
  cases hpu : p u with
  | ok a u1 => simp [hpu] at herr
  | error e1 u1 =>
    simp [hpu] at herr
    exact hh e1 (hp u e1 u1 hpu) u1 e t herr

theorem nosee_sailTryCatch {α : Type} (p : M α) (h : ArmFull.exception → M α)
    (hp : NoSEE p) (hh : ∀ u, EL0.seeErr (Sail.Error.User u) = false → NoSEE (h u)) :
    NoSEE (PreSail.sailTryCatch p h) := by
  unfold PreSail.sailTryCatch
  refine nosee_tryCatch p _ hp (fun e he => ?_)
  cases e with
  | User u => exact hh u he
  | _ => exact nosee_throw _ he

theorem nosee_armTryCatch {α : Type} (p : M α) (h : ArmFull.exception → M α)
    (hp : NoSEE p) (hh : ∀ u, EL0.seeErr (Sail.Error.User u) = false → NoSEE (h u)) :
    NoSEE (ArmFull.sailTryCatch p h) :=
  nosee_sailTryCatch p h hp hh

theorem noseeClosed : EL0.ClosedCore NoSEE where
  pure := nosee_pure
  bind := nosee_bind
  throw := nosee_throw
  chooseAt := nosee_chooseAt


theorem nosee_runME_ni {α : Type}
    (m : PreSailME ArmFull.Regs oracleChoiceSource ArmFull.exception α α)
    (hm : NoSEE (ExceptT.run m)) (hni : EL0.NI (ExceptT.run m)) :
    NoSEE (PreSail.PreSailME.run m) := by
  intro u e t herr
  unfold PreSail.PreSailME.run at herr
  simp only [Bind.bind, EStateM.bind] at herr
  cases h : ExceptT.run m u with
  | error e1 t1 => simp [h] at herr; rcases herr with ⟨rfl, rfl⟩; exact hm u e1 t1 h
  | ok r t1 =>
    rw [h] at herr; dsimp only at herr
    cases r with
    | ok a => simp [Pure.pure, EStateM.pure] at herr
    | error ex =>
      cases ex with
      | inl e1 =>
        simp [throw, MonadExcept.throw, MonadExceptOf.throw, EStateM.throw] at herr
        rcases herr with ⟨rfl, rfl⟩
        exact hni u e t h
      | inr a => simp [Pure.pure, EStateM.pure] at herr

theorem nosee_runSME_ni {α : Type} (m : ArmFull.SailME α α)
    (hm : NoSEE (ExceptT.run m)) (hni : EL0.NI (ExceptT.run m)) :
    NoSEE (ArmFull.SailME.run m) :=
  nosee_runME_ni m hm hni

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
