/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleScalarFPArithmetic
public import IsaWitness.Std.UserView.Leak.Internal.LeakKey
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleScalarFPArithmetic
import all IsaWitness.Std.UserView.Leak.Internal.Leak
import all IsaWitness.Std.Forms.ScalarFP.Execution
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Forms.ScalarFP.Special
import all IsaWitness.Std.Forms.ScalarFP.Exception
import all IsaWitness.Std.Forms.ScalarFP.Effects
import all IsaWitness.Std.Model.Run

public section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.ScalarFP
set_option autoImplicit false
set_option linter.unusedSimpArgs false

theorem quietNaN_no_occurrence (s : State) :
    ((processNaN .single 0x7fc00000#32 0#64 true .FPType_QNaN (Or.inr rfl)).lower
      (fun _ => .done)).run s = .ok () s := by
  unfold processNaN
  have noDefault : (_get_FPCRType_DN 0#64 == 1#1) = false := by decide +kernel
  simp (config := {decide := true}) only [Bind.bind, Effects.bind, Pure.pure, Effects.lower,
    noDefault, Bool.false_eq_true, ↓reduceIte, Prog.run_done]

theorem signalingNaN_has_occurrence (s : State) :
    ((processNaN .single 0x7f800001#32 0#64 true .FPType_SNaN (Or.inl rfl)).lower
      (fun _ => .done)).run s =
      .ok () {bumpState 890 s with regs := setCumulative .FPExc_InvalidOp s.regs} := by
  unfold processNaN
  have noDefault : (_get_FPCRType_DN 0#64 == 1#1) = false := by decide +kernel
  have noTrap : trapEnabled .FPExc_InvalidOp 0#64 = false := by decide +kernel
  simp (config := {decide := true}) only [Bind.bind, Effects.bind, Pure.pure, Effects.lower, Effects.signal,
    noDefault, Bool.false_eq_true, ↓reduceIte, processException, exceptionGate, noTrap, setFlag,
    Prog.run_bump, Prog.run_setRegs, Prog.run_done]
  rfl

theorem signalingNaN_changes_occurrence (s : State) :
    (bumpState 890 s).choiceOcc.getD 890 0 = s.choiceOcc.getD 890 0 + 1 := by
  simp (config := {decide := true}) only [bumpState, Std.ExtHashMap.getD_insert, Std.HashMap.getD_insert,
    ↓reduceIte]

/-- Swap the binary32 NaN encoding at the first vector source. -/
def nanSourceState (s : State) (value : BitVec 32) : State :=
  {s with regs := {s.regs with _Z := s.regs._Z.set 0 (value.zeroExtend 2048)}}

private theorem nanSources_public (s : State) (x y : BitVec 32) :
    UserContentRegsEq (nanSourceState s x).regs (nanSourceState s y).regs :=
  userContentRegsEq_of_key (d := s.regs) rfl

private theorem nanSource_read (s : State) (value : BitVec 32) :
    SimdReg.readV 0 32 (nanSourceState s value).regs = value := by
  simp [nanSourceState, SimdReg.readV, Sail.BitVec.extractLsb, Sail.BitVec.castWidth_eq]
  ext i hi
  simp [BitVec.extractLsb, BitVec.getElem_extractLsb']

/-- Equal-public binary32 sources can select opposite NaN classes at
the real operand read. The numerical control register stays equal. -/
theorem scalarBinaryNaNOperands (s : State) :
    ∃ left right,
      UserContentRegsEq left.regs right.regs ∧ PublicFPControl left right ∧
      ¬ ScalarCalculationInputs 0#2 (fun fmt => binaryOperands fmt 0 1) left right := by
  let left := nanSourceState s 0x7fc00000
  let right := nanSourceState s 0x7f800001
  refine ⟨left, right, nanSources_public s _ _, PublicFPControl.intro rfl, ?_⟩
  intro inputs
  have operands := (inputs.2 .single (by rfl)).eq
  have same := congrArg Prod.fst operands
  change SimdReg.readV 0 32 left.regs = SimdReg.readV 0 32 right.regs at same
  rw [nanSource_read, nanSource_read] at same
  exact (by decide : (0x7fc00000#32) ≠ 0x7f800001#32) same

/-- The fused operation can similarly see a signaling or quiet addend
with identical public state and FPCR. -/
theorem scalarFusedNaNOperands (s : State) :
    ∃ left right,
      UserContentRegsEq left.regs right.regs ∧ PublicFPControl left right ∧
      ¬ ScalarCalculationInputs 0#2 (fun fmt => fusedOperands fmt 0 1 2) left right := by
  let left := nanSourceState s 0x7fc00000
  let right := nanSourceState s 0x7f800001
  refine ⟨left, right, nanSources_public s _ _, PublicFPControl.intro rfl, ?_⟩
  intro inputs
  have operands := (inputs.2 .single (by rfl)).eq
  have same := congrArg Prod.fst operands
  change SimdReg.readV 0 32 left.regs = SimdReg.readV 0 32 right.regs at same
  rw [nanSource_read, nanSource_read] at same
  exact (by decide : (0x7fc00000#32) ≠ 0x7f800001#32) same

theorem nanDispatch_quiet (s : State) :
    ((processNaNs .single .FPType_QNaN .FPType_Zero 0x7fc00000#32 0#32 0#64 true).lower
      (fun _ => .done)).run s = .ok () (bumpState 920 (bumpState 919 s)) := by
  have ah : (_get_FPCRType_AH 0#64 == 1#1) = false := by decide +kernel
  have dn : (_get_FPCRType_DN 0#64 == 1#1) = false := by decide +kernel
  simp (config := {decide := true}) only [processNaNs, processNaN, Bind.bind, Effects.bind, Pure.pure,
    Functor.map, Function.comp_apply, Effects.sample, Effects.alternateFP, Effects.lower,
    Prog.run_choose, Prog.run_peek, Prog.run_done, ah, dn, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨_, bool⟩ := undef_pure .bool True.intro (nextLabel 919 s) (bumpState 919 s)
  rw [bool]
  dsimp only
  let t := bumpState 919 s
  obtain ⟨_, bits⟩ := undef_pure (.bits 32) True.intro (nextLabel 920 t) (bumpState 920 t)
  rw [bits]
  simp only [↓reduceDIte, Effects.lower, Prog.run_done]
  rfl

theorem nanDispatch_signaling (s : State) :
    ((processNaNs .single .FPType_SNaN .FPType_Zero 0x7f800001#32 0#32 0#64 true).lower
      (fun _ => .done)).run s =
      .ok () {bumpState 890 (bumpState 920 (bumpState 919 s)) with
        regs := setCumulative .FPExc_InvalidOp s.regs} := by
  have ah : (_get_FPCRType_AH 0#64 == 1#1) = false := by decide +kernel
  have dn : (_get_FPCRType_DN 0#64 == 1#1) = false := by decide +kernel
  have noTrap : trapEnabled .FPExc_InvalidOp 0#64 = false := by decide +kernel
  simp (config := {decide := true}) only [processNaNs, processNaN, Bind.bind, Effects.bind, Pure.pure,
    Functor.map, Function.comp_apply, Effects.sample, Effects.alternateFP, Effects.lower, Effects.signal,
    Prog.run_choose, Prog.run_peek, Prog.run_done, ah, dn, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    processException, exceptionGate, noTrap, setFlag, Prog.run_bump, Prog.run_setRegs]
  obtain ⟨_, bool⟩ := undef_pure .bool True.intro (nextLabel 919 s) (bumpState 919 s)
  rw [bool]
  dsimp only
  let t := bumpState 919 s
  obtain ⟨_, bits⟩ := undef_pure (.bits 32) True.intro (nextLabel 920 t) (bumpState 920 t)
  rw [bits]
  simp only [↓reduceDIte, Effects.lower, processException, exceptionGate,
    Prog.run_bump, Prog.run_setRegs, Prog.run_done, Bool.false_eq_true, ↓reduceIte, setFlag, noTrap]
  rfl

end IsaWitness.Std.Leak
end
