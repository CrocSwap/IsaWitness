/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.BtypeNext.Defs
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame

/-!
# `Release.BtypeNext.EndFrame`: nothing after `userEnd`'s `BTypeNext := 0` write touches it (D1960)

`userEnd_split3` cuts `userEnd` at the write. `endPost_btn`: `endPost` (the PC advance,
`AArch32_ITAdvance`, `SSAdvance`) keeps `BTypeNext` on every result, ok or raised (whole-run
projection frames of the three model functions, composed through the binds).
-/

@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Kit.Core.ObservationFrame
namespace IsaWitness.Release.BtypeNext
set_option autoImplicit false
set_option maxRecDepth 100000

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

end IsaWitness.Release.BtypeNext
