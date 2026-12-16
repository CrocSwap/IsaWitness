/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.CycleStmt
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame

/-!
# `Step.Internal.BtypeNextEnd`: `userEnd` returns only with `BTypeNext = 0` (D1960)

`userEnd_split3` cuts `userEnd` at its `BTypeNext := 0` write. `endPost_btn`: `endPost` (the PC
advance, `AArch32_ITAdvance`, `SSAdvance`) keeps `BTypeNext` on every result (whole-run projection
frames of the three model functions, composed through the binds). Hence `userEnd_ok_btypeNext`.
Exported by `Step.Export.BtypeNextEnd`.
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Kit.Core.ObservationFrame
namespace IsaWitness.ModelIface.Step.BtypeNextEnd
set_option autoImplicit false
set_option maxRecDepth 100000

/-- The projection `BTypeNext`. -/
def btnP (s : State) : BitVec 2 := s.regs.BTypeNext

/-- `userEnd` before its `BTypeNext := 0` write. -/
def endPre : SailM Unit := do
  (SPEPostExecution ())
  writeReg Register.InGuardedPage false
  let w__8 ← (( do (AArch64_ExecutingERETInstr ()) ) : SailM Bool )
  if ((! w__8) : Bool)
  then
    (do
      let w__9 ← (( do readReg Register.PSTATE ) : SailM ProcState )
      let w__10 ← (( do readReg Register.BTypeNext ) : SailM (BitVec 2) )
      writeReg Register.PSTATE { w__9 with BTYPE := w__10 })
  else (pure (()))

/-- `userEnd` after its `BTypeNext := 0` write. -/
def endPost : SailM Unit := do
  let w__11 ← (( do readReg Register.__BranchTaken ) : SailM Bool )
  if ((! w__11) : Bool)
  then
    (do
      let w__12 ← (( do readReg Register._PC ) : SailM (BitVec 64) )
      let w__13 ← (( do (ThisInstrLength ()) ) : SailM Int )
      writeReg Register._PC (Sail.BitVec.extractLsb (BitVec.addInt w__12 (fdiv_int w__13 8)) 63 0))
  else (pure (()))
  let w__14 ← (( do readReg Register.ShouldAdvanceIT ) : SailM Bool )
  if (w__14 : Bool) then (AArch32_ITAdvance ()) else (pure (()))
  let w__15 ← (( do readReg Register.ShouldAdvanceSS ) : SailM Bool )
  if (w__15 : Bool) then (SSAdvance ()) else (pure (()))

private theorem ite_bind' {m : Type → Type} [Monad m] {α β : Type} (c : Prop) [Decidable c]
    (x y : m α) (f : α → m β) :
    ((if c then x else y) >>= f) = if c then x >>= f else y >>= f := by
  split <;> rfl

theorem userEnd_split3 :
    (userEnd : SailM Unit) = (do endPre; writeReg Register.BTypeNext 0b00#2; endPost) := by
  simp only [userEnd, endPre, endPost, bind_assoc, ite_bind', pure_bind]

source_projection_frame ssAdvance_btn : fun (u : Unit) => SSAdvance u using btnP
source_projection_frame itAdvance_btn : fun (u : Unit) => AArch32_ITAdvance u using btnP
source_projection_frame thisInstrLength_btn : fun (u : Unit) => ThisInstrLength u using btnP

/-- `m` keeps `BTypeNext` on every result. -/
def KeepsBtn {α : Type} (m : SailM α) : Prop := ∀ s, btnP (stateOf (m s)) = btnP s

theorem keepsBtn_bind {α β : Type} {m : SailM α} {k : α → SailM β} (hm : KeepsBtn m)
    (hk : ∀ a, KeepsBtn (k a)) : KeepsBtn (m >>= k) := by
  intro s
  show btnP (stateOf (EStateM.bind m k s)) = btnP s
  have h1 := hm s
  unfold EStateM.bind
  cases h : m s with
  | ok a t => rw [h] at h1; exact (hk a t).trans h1
  | error e t => rw [h] at h1; exact h1

theorem keepsBtn_ite {α : Type} {c : Prop} [Decidable c] {a b : SailM α} (ha : KeepsBtn a)
    (hb : KeepsBtn b) : KeepsBtn (if c then a else b) := by
  split <;> assumption

theorem keepsBtn_pure {α : Type} (v : α) : KeepsBtn (pure v : SailM α) := fun _ => rfl

theorem keepsBtn_read {α : Type} (r : RegisterRef Regs α) : KeepsBtn (readReg r : SailM α) :=
  fun _ => rfl

theorem keepsBtn_writePC (v : BitVec 64) : KeepsBtn (writeReg Register._PC v : SailM Unit) :=
  fun _ => rfl

theorem endPost_btn : KeepsBtn endPost := by
  unfold endPost
  dsimp only
  repeat (first
    | exact keepsBtn_pure _
    | exact keepsBtn_read _
    | exact keepsBtn_writePC _
    | exact fun s => ssAdvance_btn () s
    | exact fun s => itAdvance_btn () s
    | exact fun s => thisInstrLength_btn () s
    | refine keepsBtn_bind ?_ fun _ => ?_
    | refine keepsBtn_ite ?_ ?_)

private theorem bind_ok {α β : Type} {m : SailM α} {k : α → SailM β} {s t : State} {b : β}
    (h : (m >>= k) s = .ok b t) : ∃ a u, m s = .ok a u ∧ k a u = .ok b t := by
  change EStateM.bind m k s = _ at h
  unfold EStateM.bind at h
  cases hm : m s with
  | ok a u => rw [hm] at h; exact ⟨a, u, rfl, h⟩
  | error e u => rw [hm] at h; cases h

/-- **`userEnd` returns only with `BTypeNext = 0`.** -/
theorem userEnd_ok_btypeNext {u t : State} (h : userEnd u = .ok () t) :
    Register.BTypeNext.get t.regs = 0#2 := by
  rw [userEnd_split3] at h
  obtain ⟨_, u1, -, h⟩ := bind_ok h
  obtain ⟨_, u2, hw, h⟩ := bind_ok h
  have hf := endPost_btn u2
  rw [h] at hf
  have hu2 : btnP u2 = 0#2 := by
    simp only [writeReg, PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet] at hw
    injection hw with _ hw
    subst hw
    rfl
  exact hf.trans hu2

end IsaWitness.ModelIface.Step.BtypeNextEnd
