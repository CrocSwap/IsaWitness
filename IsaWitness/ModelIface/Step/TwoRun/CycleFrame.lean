/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.S3Fetch
public import IsaWitness.Cycle.Interface.CycleStmt
public import IsaWitness.ModelIface.Step.Shims

/-!
# `ModelIface.Step.TwoRun.CycleFrame`: single-run facts for the instruction frame (C6 2a, D1678)

The steps of `userBody` around the fetched instruction, in closed form for one run:
* `userPrefix_run`: under `EdesrZero`, `userPrefix` returns the encoding and word drawn at the
  fixed labels 7637 / 7638 (`prefixDrawn` of the choice state) and only sets `EDSCR.PipeAdv`
  (`S3Fetch.pipeReg`); `pipe_frames` is its footprint, `[_EDSCR]`.
* `userFetchAddr_run'`: in AArch64, `userFetchAddr` returns `_PC` and sets the constants
  `ShouldAdvanceIT := false`, `ShouldAdvanceSS := true` (`fetchAddrSet`, footprint `fetchAddrFp`;
  `fetchAddr_frames`, `fetchAddr_agree`: both runs write the same values).
-/

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.ModelIface.Arch.S3Fetch
namespace IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false

/-- The encoding and word `userPrefix` draws (fixed labels 7637 / 7638). -/
@[expose] noncomputable def prefixDrawn (cs : oracleChoiceSource.α) : __InstrEnc × BitVec 32 :=
  ([__InstrEnc.__A64, __InstrEnc.__A32, __InstrEnc.__T16, __InstrEnc.__T32].get
      (oracleChoiceSource.chooseAt
        (Primitive.fin [__InstrEnc.__A32, __InstrEnc.__T16, __InstrEnc.__T32].length)
        ((ChoiceLabel.site 7637).child 0) cs),
    oracleChoiceSource.chooseAt (Primitive.bitvector 32) (ChoiceLabel.site 7638) cs)

/-- Single run: under `EdesrZero`, `userPrefix` returns `prefixDrawn` and sets `EDSCR.PipeAdv`. -/
theorem userPrefix_run [hF : IsaWitness.ModelIface.Arch.S3Fetch.Facts] (s : State)
    (hz : EdesrZero s.regs) :
    userPrefix s = .ok (prefixDrawn s.choiceState) (setReg pipeReg () s) := by
  have hedscr : EDSCR_read () s = .ok (Exception.edscrB s.regs) s := rfl
  have hpw := hF.pipeWrite_run s
  have hz' : Register.EDESR.get (setReg pipeReg () s).regs = 0#32 := hz
  have hisz : (!IsZero (Register.EDESR.get (setReg pipeReg () s).regs)) = false := by
    rw [hz']; decide
  unfold userPrefix
  simp only [bind, EStateM.bind, undefined___InstrEnc, internal_pick_at,
    PreSail.internal_pick_at, PreSail.chooseAt, PreSail.undefined_bitvector_at,
    get, getThe, MonadStateOf.get, EStateM.get, hedscr, hpw, PreSail.readReg_apply,
    readReg, hisz, Bool.false_eq_true, ite_false, pure, EStateM.pure]
  rfl

/-- The `EDSCR.PipeAdv` write touches only `_EDSCR`. -/
theorem pipe_frames : Footprint.Frames [.bBitVec_32 ._EDSCR] (pipeReg.set ()) := by
  intro r
  simp only [Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy, pipeReg,
    Register._EDSCR, Regs.ref_BitVec_32]
  have h : (r.bank_BitVec_32.set ._EDSCR
      (_update_EDSCR_Type_PipeAdv (IsaWitness.Std.Exception.edscrB r) 1#1)).set
      ._EDSCR (r.bank_BitVec_32 ._EDSCR) = r.bank_BitVec_32 := by
    funext k; simp only [RegMap.set]; by_cases hk : k = ._EDSCR <;> simp [hk]
  rw [h]

/-- The register update of `userFetchAddr`. -/
@[expose] def fetchAddrSet (r : Regs) : Regs :=
  { r with ShouldAdvanceIT := false, ShouldAdvanceSS := true }

/-- The footprint of `fetchAddrSet`. -/
@[expose] def fetchAddrFp : Footprint := [.field .ShouldAdvanceIT, .field .ShouldAdvanceSS]

/-- Single run: in AArch64, `userFetchAddr` returns `_PC` and applies `fetchAddrSet`. -/
theorem userFetchAddr_run' [hF : IsaWitness.ModelIface.Arch.S3Fetch.Facts] (s : State)
    (a64 : s.regs.PSTATE.nRW = 0#1) :
    userFetchAddr s = .ok s.regs._PC { s with regs := fetchAddrSet s.regs } := by
  unfold userFetchAddr
  have hb : ((s.regs.PSTATE.nRW == 1#1) = true) = False := by simp [a64]
  simp only [bind, EStateM.bind, PreSail.readReg_apply, readReg, Register.PSTATE,
    pure, EStateM.pure, hb, ite_false, writeReg, PreSail.writeReg,
    hF.thisInstrAddr64_run]
  rfl

theorem fetchAddr_frames : fetchAddrFp.Frames fetchAddrSet := by
  intro r
  cases r
  rfl

/-- Both runs write the same constants. -/
theorem fetchAddr_agree (r r' : Regs) : Agree fetchAddrFp (fetchAddrSet r) (fetchAddrSet r') := by
  intro l hl
  simp only [fetchAddrFp, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> cases r' <;> rfl

end IsaWitness.ModelIface.Step.TwoRun
