/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.DecodeNoErr
public import IsaWitness.Release.Export.FormsStepDataProcRegA
public import IsaWitness.Release.Export.FormsStepDataProcImm

/-!
# `Release.TwoRun.DecodeNoErrAlu`: the ALU/shift words' decode cannot fail (CT0)

For the card's `ADD`, `SUB`, `AND`, `BIC`, `ORN`, `ORR` (shifted register) and `UBFM` words: when
the fields are valid (`bad x = false`: shift ≠ `0b11`, and `imm6 < 32` when `sf = 0`; for `UBFM`
not `wrongFields` and the masks exist; `decide` at a concrete word) the decode returns normally
from every `UserReady` state with no branch-target fault after the `SEE` write (`hbf`;
`btiFault_of_btype` gives it from `BTYPE = 0`). So `hnoerr` holds there.
Not a CT0 claim.
-/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Forms.Impl
open IsaWitness.Std (State UserReady btiFault)
open IsaWitness.Release.FormsStep.DataProcImm (step_ubfm_data)
open IsaWitness.Release.FormsStep.DataProcRegA (step_add_shift_data step_sub_shift_data
  step_and_shift_data step_bic_shift_data step_orn_shift_data step_orr_shift_data)
set_option autoImplicit false

theorem addSubShift_noFail (S op : Bool) (x : Forms.AddSubShift.Fields)
    (hx : Forms.AddSubShift.bad x = false) : NoFailProg (Forms.AddSubShift.execProg S op x) := by
  simp only [Forms.AddSubShift.execProg, hx, Bool.false_eq_true, ↓reduceIte]
  exact .bump (.bump (.bump (.setRegs .done)))

theorem logicalShift_noFail (o : LogicalOp) (inv fl : Bool) (x : Forms.LogicalShift.Operands)
    (hx : Forms.LogicalShift.bad x = false) :
    NoFailProg (Forms.LogicalShift.execProg o inv fl x) := by
  simp only [Forms.LogicalShift.execProg, hx, Bool.false_eq_true, ↓reduceIte]
  exact NoFailProg.bumps (.setRegs .done) _

variable {real : Type} [SailReal real] [SailReal.Laws real]

theorem addShift_decode_ok (x : Forms.AddSubShift.Fields) (hx : Forms.AddSubShift.bad x = false)
    (pc : Int) {s : State} (hu : UserReady Forms.AddSubShift.Add.form s)
    (hbf : ∀ s2 : State, s2.regs =
      Register.SEE.set Forms.AddSubShift.Add.form.seeIndex s.regs → btiFault s2 = false) :
    ∃ t, (__DecodeA64 (real := real) pc (Forms.AddSubShift.Add.data.encode x) : SailM Unit) s =
      .ok () t :=
  btiStep_decode_ok rfl step_add_shift_data x pc hu hbf (addSubShift_noFail _ _ x hx)

theorem subShift_decode_ok (x : Forms.AddSubShift.Fields) (hx : Forms.AddSubShift.bad x = false)
    (pc : Int) {s : State} (hu : UserReady Forms.AddSubShift.Sub.form s)
    (hbf : ∀ s2 : State, s2.regs =
      Register.SEE.set Forms.AddSubShift.Sub.form.seeIndex s.regs → btiFault s2 = false) :
    ∃ t, (__DecodeA64 (real := real) pc (Forms.AddSubShift.Sub.data.encode x) : SailM Unit) s =
      .ok () t :=
  btiStep_decode_ok rfl step_sub_shift_data x pc hu hbf (addSubShift_noFail _ _ x hx)

theorem andShift_decode_ok (x : Forms.LogicalShift.And.Fields)
    (hx : Forms.LogicalShift.bad (Forms.LogicalShift.And.operands x) = false)
    (pc : Int) {s : State} (hu : UserReady Forms.LogicalShift.And.form s)
    (hbf : ∀ s2 : State, s2.regs =
      Register.SEE.set Forms.LogicalShift.And.form.seeIndex s.regs → btiFault s2 = false) :
    ∃ t, (__DecodeA64 (real := real) pc (Forms.LogicalShift.And.data.encode x) : SailM Unit) s =
      .ok () t :=
  btiStep_decode_ok rfl step_and_shift_data x pc hu hbf (logicalShift_noFail _ _ _ _ hx)

theorem bicShift_decode_ok (x : Forms.LogicalShift.Bic.Fields)
    (hx : Forms.LogicalShift.bad (Forms.LogicalShift.Bic.operands x) = false)
    (pc : Int) {s : State} (hu : UserReady Forms.LogicalShift.Bic.form s)
    (hbf : ∀ s2 : State, s2.regs =
      Register.SEE.set Forms.LogicalShift.Bic.form.seeIndex s.regs → btiFault s2 = false) :
    ∃ t, (__DecodeA64 (real := real) pc (Forms.LogicalShift.Bic.data.encode x) : SailM Unit) s =
      .ok () t :=
  btiStep_decode_ok rfl step_bic_shift_data x pc hu hbf (logicalShift_noFail _ _ _ _ hx)

theorem ornShift_decode_ok (x : Forms.LogicalShift.Orn.Fields)
    (hx : Forms.LogicalShift.bad (Forms.LogicalShift.Orn.operands x) = false)
    (pc : Int) {s : State} (hu : UserReady Forms.LogicalShift.Orn.form s)
    (hbf : ∀ s2 : State, s2.regs =
      Register.SEE.set Forms.LogicalShift.Orn.form.seeIndex s.regs → btiFault s2 = false) :
    ∃ t, (__DecodeA64 (real := real) pc (Forms.LogicalShift.Orn.data.encode x) : SailM Unit) s =
      .ok () t :=
  btiStep_decode_ok rfl step_orn_shift_data x pc hu hbf (logicalShift_noFail _ _ _ _ hx)

theorem orrShift_decode_ok (x : Forms.LogicalShift.Orr.Fields)
    (hx : Forms.LogicalShift.bad (Forms.LogicalShift.Orr.operands x) = false)
    (pc : Int) {s : State} (hu : UserReady Forms.LogicalShift.Orr.form s)
    (hbf : ∀ s2 : State, s2.regs =
      Register.SEE.set Forms.LogicalShift.Orr.form.seeIndex s.regs → btiFault s2 = false) :
    ∃ t, (__DecodeA64 (real := real) pc (Forms.LogicalShift.Orr.data.encode x) : SailM Unit) s =
      .ok () t :=
  btiStep_decode_ok rfl step_orr_shift_data x pc hu hbf (logicalShift_noFail _ _ _ _ hx)

theorem bitfield_noFail (ext inz : Bool) (x : Forms.MaskImmediate.Fields)
    (hw : Forms.Bitfield.wrongFields x = false) (hm : (Forms.Bitfield.masks x).isSome = true) :
    NoFailProg (Forms.Bitfield.execProg ext inz x) := by
  unfold Forms.Bitfield.execProg
  rw [if_neg (by simp [hw])]
  match h : Forms.Bitfield.masks x, hm with
  | some (_, _), _ => exact .setRegs .done

theorem ubfm_decode_ok (x : Forms.MaskImmediate.Fields) (hw : Forms.Bitfield.wrongFields x = false)
    (hm : (Forms.Bitfield.masks x).isSome = true) (pc : Int) {s : State}
    (hu : UserReady Forms.Bitfield.Ubfm.form s)
    (hbf : ∀ s2 : State, s2.regs =
      Register.SEE.set Forms.Bitfield.Ubfm.form.seeIndex s.regs → btiFault s2 = false) :
    ∃ t, (__DecodeA64 (real := real) pc (Forms.Bitfield.Ubfm.data.encode x) : SailM Unit) s =
      .ok () t :=
  guardedBtiStep_decode_ok rfl step_ubfm_data x pc hu
    (by simp [Forms.Bitfield.rejectsBeforeBti, hw, hm]) hbf (bitfield_noFail _ _ x hw hm)

end IsaWitness.Release.TwoRun
