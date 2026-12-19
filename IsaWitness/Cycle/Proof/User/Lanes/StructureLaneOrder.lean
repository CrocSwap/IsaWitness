/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Lanes.LaneAgree
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.LoadStore.SIMDStructureLane

@[expose] public noncomputable section

/-! # User Lane L5A (`M3`): `StructureLaneOrder` — `LaneFault` prepend and lane error inversion -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.SimdReg
open IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false
set_option linter.unusedSimpArgs false

theorem LaneFault.prepend {ts : List (Fin 32)} {a b : UserRegs} {u : State} {i : Fin 32}
    (hab : LaneAgree [i] a b) (h : LaneFault ts b u) : LaneFault (i :: ts) a u := by
  obtain ⟨pre, j, rest, rfl, ⟨same, vals⟩, more⟩ := h
  refine ⟨i :: pre, j, rest, rfl, ⟨?_, ?_⟩, more⟩
  · have e := congrArg (fun r : UserRegs => {r with vlow := (projRegs u).vlow}) hab.1
    exact e.trans same
  · intro k hk
    simp only [List.mem_cons, not_or] at hk
    exact (hab.2 k (by simpa using hk.1)).trans (vals k hk.2)

theorem LaneAgree.of_updateZ (t : State) (i : Fin 32) (v : BitVec 2048) :
    LaneAgree [i] (projRegs t) (projRegs {t with regs := SimdReg.updateZ i v t.regs}) := by
  refine ⟨rfl, ?_⟩
  intro j h
  have ne : j.val ≠ i.val := fun eq => h (by simp [Fin.ext eq])
  simp [projRegs, SimdReg.updateZ, Ne.symm ne]

theorem thenProg_run (p q : Prog) (s : State) :
    (p.thenProg q).run s = (p.run >>= fun _ => q.run) s := by
  induction p generalizing s with
  | done => rfl
  | setRegs g fp k ih =>
    simp only [Prog.thenProg, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, set, MonadStateOf.set, EStateM.set]
    exact ih _
  | bump site k ih =>
    simp only [Prog.thenProg, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, set, MonadStateOf.set, EStateM.set]
    exact ih _
  | skip fs k ih =>
    simp only [Prog.thenProg, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, set, MonadStateOf.set, EStateM.set]
    cases skipSites (fs s.regs) s with
    | ok _ u => exact ih u
    | error _ _ => rfl
  | peek f k ih =>
    simp only [Prog.thenProg, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get]
    exact ih _ _
  | choose site d k ih =>
    simp only [Prog.thenProg, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, set, MonadStateOf.set, EStateM.set]
    cases PreSail.occLabel site s with
    | ok a u1 =>
      dsimp only
      cases d.run a u1 with
      | ok v u => exact ih v u
      | error e u => rfl
    | error e u => rfl
  | test c t e iht ihe =>
    simp only [Prog.thenProg, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get]
    split
    · exact iht s
    · exact ihe s
  | call c k ih =>
    simp only [Prog.thenProg, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get]
    cases (c s).run s with
    | ok v u => exact ih v u
    | error e u => rfl
  | raise e =>
    simp only [Prog.thenProg, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, throw, throwThe, MonadExceptOf.throw, EStateM.throw]

/-- Invert an error from `loadStructureLane` given `writeV` returns on the post-read state. -/
theorem loadStructureLane_error_cases {sz : StructureSize} {e : Nat} {rt : Fin 32}
    {addr : BitVec 64} {acc : AccessDescriptor} {k : Prog} {s t : State}
    {err : Sail.Error exception}
    (h : (loadStructureLane sz e rt addr acc k).run s = .error err t)
    (hwRet : ∀ (b : BitVec (sz.lane.bytes * 8)) (u : State),
      ∃ v, (SimdReg.writeV rt (fun _ =>
        structureElemPut sz e (SimdReg.readV rt sz.bits s.regs) b)).run u = .ok () v) :
    Mem_read addr sz.lane.bytes acc s = .error err t ∨
    ∃ (b : BitVec (sz.lane.bytes * 8)) (u v : State),
      Mem_read addr sz.lane.bytes acc s = .ok b u ∧
      (SimdReg.writeV rt (fun _ => structureElemPut sz e (SimdReg.readV rt sz.bits s.regs) b)).run
        u = .ok () v ∧
      k.run v = .error err t := by
  cases sz with | mk q lane =>
  cases lane <;> (
    simp only [loadStructureLane, Prog.run, Call.run, Mem.Call.run,
      bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at h
    cases hr : Mem_read addr ({ quad := q, lane := _ } : StructureSize).lane.bytes acc s with
    | error f u =>
      left
      rw [hr] at h
      cases h
      rfl
    | ok b u =>
      obtain ⟨v, hw⟩ := hwRet b u
      refine Or.inr ⟨b, u, v, rfl, hw, ?_⟩
      rw [hr] at h
      simp only [thenProg_run, bind, EStateM.bind] at h
      rw [hw] at h
      exact h)

end IsaWitness.Cycle.Proof.User.Lanes
