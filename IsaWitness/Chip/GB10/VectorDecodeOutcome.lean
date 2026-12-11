/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
public import IsaWitness.Chip.GB10.ReleaseFpEntryOutcome
import IsaWitness.Chip.GB10.ReleaseBtiOutcome
import IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.VectorCycleReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.DecoderOutcomeCompose
public import IsaWitness.Std.UserView.Decode.Forms.Internal.VectorArithmeticNoME
import all IsaWitness.Std.UserView.Decode.Forms.Internal.VectorArithmeticNoME
import all IsaWitness.Std.Forms.VectorArithmetic.AddVector
import all IsaWitness.Std.Forms.VectorArithmetic.AddpScalar
import all IsaWitness.Std.Forms.VectorArithmetic.AddpVector
import all IsaWitness.Std.Forms.VectorArithmetic.Addv
import all IsaWitness.Std.Forms.VectorArithmetic.CmeqReg
import all IsaWitness.Std.Forms.VectorArithmetic.CmeqZero
import all IsaWitness.Std.Forms.VectorArithmetic.CmgeZero
import all IsaWitness.Std.Forms.VectorArithmetic.CmgeZeroScalar
import all IsaWitness.Std.Forms.VectorArithmetic.Cmhi
import all IsaWitness.Std.Forms.VectorArithmetic.Cmhs
import all IsaWitness.Std.Forms.VectorArithmetic.CmltZero
import all IsaWitness.Std.Forms.VectorArithmetic.Cnt
import all IsaWitness.Std.Forms.VectorArithmetic.Rev32
import all IsaWitness.Std.Forms.VectorArithmetic.Rev64
import all IsaWitness.Std.Forms.VectorArithmetic.ShlVector
import all IsaWitness.Std.Forms.VectorArithmetic.Shrn
import all IsaWitness.Std.Forms.VectorArithmetic.Sshll
import all IsaWitness.Std.Forms.VectorArithmetic.SubVector
import all IsaWitness.Std.Forms.VectorArithmetic.Uadalp
import all IsaWitness.Std.Forms.VectorArithmetic.Uaddlp
import all IsaWitness.Std.Forms.VectorArithmetic.Umaxp
import all IsaWitness.Std.Forms.VectorArithmetic.Umaxv
import all IsaWitness.Std.Forms.VectorArithmetic.UnsignedRightShiftForms
import all IsaWitness.Std.Forms.VectorArithmetic.Ushl
import all IsaWitness.Std.Forms.VectorArithmetic.Ushll
import all IsaWitness.Std.Forms.VectorArithmetic.WidenAddForms
import all IsaWitness.Std.Forms.VectorArithmetic.Xtn
public import IsaWitness.Std.UserView.Decode.Forms.Internal.VectorLogicalNoME
import all IsaWitness.Std.UserView.Decode.Forms.Internal.VectorLogicalNoME
import all IsaWitness.Std.Forms.VectorLogical.Not
public import IsaWitness.Std.UserView.Decode.Forms.Internal.VectorPermuteNoME
import all IsaWitness.Std.UserView.Decode.Forms.Internal.VectorPermuteNoME
import all IsaWitness.Std.Forms.VectorPermute.Ext
import all IsaWitness.Std.Forms.VectorPermute.Uzp1
import all IsaWitness.Std.Forms.VectorPermute.Zip1
public import IsaWitness.Std.UserView.Decode.Forms.Internal.VectorTransferNoME
import all IsaWitness.Std.UserView.Decode.Forms.Internal.VectorTransferNoME
import all IsaWitness.Std.Forms.VectorTransfer.Umov
import all IsaWitness.Std.Forms.VectorTransfer.DupGeneral
import all IsaWitness.Std.Forms.VectorTransfer.DupScalar
import all IsaWitness.Std.Forms.VectorTransfer.DupVector
import all IsaWitness.Std.Forms.VectorTransfer.InsGeneral
import all IsaWitness.Std.Forms.VectorTransfer.InsVector
import all IsaWitness.Std.Forms.VectorTransfer.Tbl

public section

/-! The release's actual SIMD execution and terminal decoder states. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.SimdReg IsaWitness.Std.VectorEnable
open IsaWitness.Std.Forms.VectorArithmetic IsaWitness.Std.Forms.VectorPermute IsaWitness.Std.Forms.VectorTransfer
open IsaWitness.Std.Forms.VectorLogical
open IsaWitness.Chip IsaWitness.Chip.GB10

namespace IsaWitness.Chip.GB10

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

private theorem vectorProgram_outcome {n : Nat} (sites : List Nat) (dst : Fin 32)
    (value : Regs → BitVec n) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (access : DecoderOutcome (AArch64_CheckFPAdvSIMDEnabled ()) s) :
    DecoderOutcome (VectorResult.prog sites dst value).run s := by
  have exactRun := checkAdvSimd_run (BtiStep.bumps sites (writeV dst value)) s
    cfg.el0 cfg.noAArch32Above cfg.aa64el0
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t =>
    have stayed : (VectorResult.prog sites dst value).run s = AArch64_CheckFPAdvSIMDEnabled () s := by
      rw [VectorResult.prog, ← exactRun]
      simp only [EStateM.bind, checked]
    exact decoderOutcome_of_eq stayed access
  | ok v t =>
    have ready : CycleExecReady t := by
      have allowed := access.2.2
      rw [checked] at allowed
      exact (cycleOutcomeReady_ok_iff).1 allowed
    let after := BtiStep.bumpsState sites t
    have readyAfter := IsaWitness.Std.UserView.Decode.cycleExecReady_sameRegs
      (t := after) (s := t) (BtiStep.bumpsState_regs _ _) ready
    obtain ⟨u, ran, payload⟩ := cycleExecReady_writeV dst value after readyAfter
    have actual : (VectorResult.prog sites dst value).run s = .ok () u := by
      rw [VectorResult.prog, ← exactRun]
      simp only [EStateM.bind, checked, BtiStep.run_bumps]
      exact ran
    exact cycleDecodeOutcome_of_ok actual payload

private theorem undefinedProgram_outcome (s : State) (phase : CycleExecReady s) :
    DecoderOutcome (Prog.raise (fun _ => .Error_Undefined ())).run s :=
  cycleDecodeOutcome_of_undefined rfl phase

private theorem vectorResult_outcome {n : Nat} {model : SailM Unit} {sites : List Nat}
    {dst : Fin 32} {value : Regs → BitVec n}
    (width : Width n) (equation : VectorResult.ResultEquation model sites dst value)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (access : DecoderOutcome (AArch64_CheckFPAdvSIMDEnabled ()) s) : DecoderOutcome model s :=
  decoderOutcome_of_eq (VectorResult.result_run width equation s cfg)
    (vectorProgram_outcome sites dst value s cfg access)

theorem gb10_decoderOutcome_atPrefix {F real : Type} [SailReal real] {f : Form}
    {encode : F → BitVec 32} {model : F → SailM Unit} {sites : List Nat}
    (x : F) (s : State) (ready : UserReady f s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x)
        (BtiStep.bumpsState sites {s with regs := Register.SEE.set f.seeIndex s.regs}))
    (ordinary : let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set f.seeIndex s.regs}
      (featureAt after.regs .FEAT_BTI = false ∨ btiFault after = false) → DecoderOutcome (model x) after) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set f.seeIndex s.regs}
  have debug := ((cycleExecReady_iff _).1 phase).1.off
  rcases decodeA64_bti_outcome_at x s ready dispatch with ⟨allowed,out⟩ | ⟨_,_,out⟩
  · have ran := ordinary allowed
    have noSee : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s) :=
      out.symm ▸ ran.2.1
    exact decoderOutcome_of_eq ((decodeExecute_eq_of_noSee (encode x) s debug noSee).trans out) ran
  · have stable : after.regs = Register.SEE.set f.seeIndex s.regs := BtiStep.bumpsState_regs _ _
    have afterPhase := IsaWitness.Std.UserView.Decode.cycleExecReady_sameRegs stable
      (cycleExecReady_see s f.seeIndex phase)
    have afterEncoding : ThisInstrA64 after.regs := by
      rw [stable]
      have original := thisInstrA64_iff.mp encoding
      exact thisInstrA64_iff.mpr original
    have afterMatch : MatchesChipFull gb10 after.regs := by rw [stable]; exact matched
    obtain ⟨t, taken, epilogue⟩ :=
      gb10_branchTargetException_outcome (pcBits after) after afterPhase afterEncoding afterMatch
    have raw : (__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s =
        .error (.User (.Error_ExceptionTaken ())) t := by rw [out, EStateM.bind, taken]
    have noSee : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s) := by
      rw [raw]
      rfl
    exact cycleDecodeOutcome_of_taken
      ((decodeExecute_eq_of_noSee (encode x) s debug noSee).trans raw) epilogue

private theorem vectorAccess_atPrefix {f : Form} (sites : List Nat) (s : State)
    (ready : UserReady f s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set f.seeIndex s.regs}
    DecoderOutcome (AArch64_CheckFPAdvSIMDEnabled ()) after := by
  let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set f.seeIndex s.regs}
  have stable : after.regs = Register.SEE.set f.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have afterPhase := IsaWitness.Std.UserView.Decode.cycleExecReady_sameRegs stable
    (cycleExecReady_see s f.seeIndex phase)
  have afterEncoding : ThisInstrA64 after.regs := by
    rw [stable]
    have original := thisInstrA64_iff.mp encoding
    exact thisInstrA64_iff.mpr original
  have afterMatch : MatchesChipFull gb10 after.regs := by rw [stable]; exact matched
  exact gb10_advSimdOutcome after (ReadyBtiStep.preparedConfig ready _ _) afterPhase afterEncoding afterMatch

private theorem decodedAdvSimdProgram_outcome {F real : Type} [SailReal real] {f : Form}
    {encode : F → BitVec 32} {model : F → SailM Unit} {decodeSites : F → List Nat}
    {exec : BtiStep.ExecSpec F}
    (dispatch : FieldReadyBtiStep.DecodeEq encode model f decodeSites)
    (equation : ReadyBtiStep.ExecEq model exec) (x : F) (s : State)
    (ready : UserReady f s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ordinary : ∀ t, ReadyBtiStep.ExecutionConfig t.regs → CycleExecReady t →
      DecoderOutcome (AArch64_CheckFPAdvSIMDEnabled ()) t → DecoderOutcome (exec.prog x).run t) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine gb10_decoderOutcome_atPrefix (model := model) x s ready phase encoding matched
    (dispatch real x s.regs._PC.toNat s ready) ?_
  dsimp only
  intro _
  let after := BtiStep.bumpsState (decodeSites x) {s with regs := Register.SEE.set f.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig after.regs := ReadyBtiStep.preparedConfig ready _ _
  have stable : after.regs = Register.SEE.set f.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have afterPhase := IsaWitness.Std.UserView.Decode.cycleExecReady_sameRegs stable
    (cycleExecReady_see s f.seeIndex phase)
  exact decoderOutcome_of_eq (equation x after cfg)
    (ordinary after cfg afterPhase (vectorAccess_atPrefix (decodeSites x) s ready phase encoding matched))

private theorem decodedVector_outcome {F real : Type} [SailReal real] {f : Form} {n : Nat}
    {encode : F → BitVec 32} {model : F → SailM Unit} {decodeSites : F → List Nat}
    {executeSites : List Nat} {dst : Fin 32} {value : Regs → BitVec n}
    (dispatch : FieldReadyBtiStep.DecodeEq encode model f decodeSites) (x : F) (s : State)
    (ready : UserReady f s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (width : Width n) (equation : VectorResult.ResultEquation (model x) executeSites dst value) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine gb10_decoderOutcome_atPrefix (model := model) x s ready phase encoding matched
    (dispatch real x s.regs._PC.toNat s ready) ?_
  dsimp only
  intro _
  exact vectorResult_outcome width equation _ (ReadyBtiStep.preparedConfig ready _ _)
    (vectorAccess_atPrefix (decodeSites x) s ready phase encoding matched)

theorem gb10_addVector_outcome {real : Type} [SailReal real] (x : AddVector.Fields) (s : State)
    (ready : UserReady AddVector.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (AddVector.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := fun _ => [])
    AddVector.decode_eq AddVector.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [AddVector.exec]
  split
  · exact vectorProgram_outcome _ _ _ t cfg checked
  · exact undefinedProgram_outcome t live


theorem gb10_addv_outcome {real : Type} [SailReal real] (x : Addv.Fields) (s : State)
    (ready : UserReady Addv.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Addv.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := fun _ => [])
    Addv.decode_eq Addv.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [Addv.exec, PairSpec.exec]
  split
  · exact undefinedProgram_outcome t live
  · exact vectorProgram_outcome _ _ _ t cfg checked


theorem gb10_cmeqReg_outcome {real : Type} [SailReal real] (x : CmeqReg.Fields) (s : State)
    (ready : UserReady CmeqReg.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (CmeqReg.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := CmeqReg.decodeSites)
    CmeqReg.decode_eq CmeqReg.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [CmeqReg.exec, PairSpec.exec]
  split
  · exact undefinedProgram_outcome t live
  · exact vectorProgram_outcome _ _ _ t cfg checked


theorem gb10_cmeqZero_outcome {real : Type} [SailReal real] (x : CmeqZero.Fields) (s : State)
    (ready : UserReady CmeqZero.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (CmeqZero.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := CmeqZero.decodeSites)
    CmeqZero.decode_eq CmeqZero.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [CmeqZero.exec, PairSpec.exec]
  split
  · exact undefinedProgram_outcome t live
  · exact vectorProgram_outcome _ _ _ t cfg checked


theorem gb10_cmgeZero_outcome {real : Type} [SailReal real] (x : CmgeZero.Fields) (s : State)
    (ready : UserReady CmgeZero.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (CmgeZero.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := CmgeZero.decodeSites)
    CmgeZero.decode_eq CmgeZero.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [CmgeZero.exec, PairSpec.exec]
  split
  · exact undefinedProgram_outcome t live
  · exact vectorProgram_outcome _ _ _ t cfg checked


theorem gb10_cmhi_outcome {real : Type} [SailReal real] (x : Cmhi.Fields) (s : State)
    (ready : UserReady Cmhi.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Cmhi.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := Cmhi.decodeSites)
    Cmhi.decode_eq Cmhi.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [Cmhi.exec, PairSpec.exec]
  split
  · exact undefinedProgram_outcome t live
  · exact vectorProgram_outcome _ _ _ t cfg checked


theorem gb10_cmltZero_outcome {real : Type} [SailReal real] (x : CmltZero.Fields) (s : State)
    (ready : UserReady CmltZero.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (CmltZero.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := CmltZero.decodeSites)
    CmltZero.decode_eq CmltZero.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [CmltZero.exec, PairSpec.exec]
  split
  · exact undefinedProgram_outcome t live
  · exact vectorProgram_outcome _ _ _ t cfg checked


theorem gb10_cnt_outcome {real : Type} [SailReal real] (x : Cnt.Fields) (s : State)
    (ready : UserReady Cnt.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Cnt.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := fun _ => [])
    Cnt.decode_eq Cnt.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [Cnt.exec]
  split
  · exact vectorProgram_outcome _ _ _ t cfg checked
  · exact undefinedProgram_outcome t live


theorem gb10_shlVector_outcome {real : Type} [SailReal real] (x : ShlVector.Fields) (s : State)
    (ready : UserReady ShlVector.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (ShlVector.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := fun _ => [])
    ShlVector.decode_eq ShlVector.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [ShlVector.exec, PairSpec.exec]
  split
  · exact undefinedProgram_outcome t live
  · exact vectorProgram_outcome _ _ _ t cfg checked


theorem gb10_umaxp_outcome {real : Type} [SailReal real] (x : Umaxp.Fields) (s : State)
    (ready : UserReady Umaxp.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Umaxp.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := fun _ => [])
    Umaxp.decode_eq Umaxp.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [Umaxp.exec, PairSpec.exec]
  split
  · exact undefinedProgram_outcome t live
  · exact vectorProgram_outcome _ _ _ t cfg checked


theorem gb10_ushll_outcome {real : Type} [SailReal real] (x : Ushll.Fields) (s : State)
    (ready : UserReady Ushll.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Ushll.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := fun _ => [])
    Ushll.decode_eq Ushll.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [Ushll.exec, PairSpec.exec]
  split
  · exact undefinedProgram_outcome t live
  · exact vectorProgram_outcome _ _ _ t cfg checked


theorem gb10_xtn_outcome {real : Type} [SailReal real] (x : Xtn.Fields) (s : State)
    (ready : UserReady Xtn.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Xtn.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := fun _ => [])
    Xtn.decode_eq Xtn.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [Xtn.exec, PairSpec.exec]
  split
  · exact undefinedProgram_outcome t live
  · exact vectorProgram_outcome _ _ _ t cfg checked


theorem gb10_addpScalar_outcome {real : Type} [SailReal real] (x : AddpScalar.Fields) (s : State)
    (ready : UserReady AddpScalar.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (AddpScalar.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := fun _ => [])
    AddpScalar.decode_eq AddpScalar.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [AddpScalar.exec, PairSpec.exec]
  split
  · exact undefinedProgram_outcome t live
  · exact vectorProgram_outcome _ _ _ t cfg checked


theorem gb10_addpVector_outcome {real : Type} [SailReal real] (x : AddpVector.Fields) (s : State)
    (ready : UserReady AddpVector.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (AddpVector.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := fun _ => [])
    AddpVector.decode_eq AddpVector.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [AddpVector.exec, PairSpec.exec]
  split
  · exact undefinedProgram_outcome t live
  · exact vectorProgram_outcome _ _ _ t cfg checked


theorem gb10_cmgeZeroScalar_outcome {real : Type} [SailReal real] (x : CmgeZeroScalar.Fields) (s : State)
    (ready : UserReady CmgeZeroScalar.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (CmgeZeroScalar.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := CmgeZeroScalar.decodeSites)
    CmgeZeroScalar.decode_eq CmgeZeroScalar.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [CmgeZeroScalar.exec]
  split
  · exact vectorProgram_outcome _ _ _ t cfg checked
  · exact undefinedProgram_outcome t live


theorem gb10_cmhs_outcome {real : Type} [SailReal real] (x : Cmhs.Fields) (s : State)
    (ready : UserReady Cmhs.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Cmhs.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := Cmhs.decodeSites)
    Cmhs.decode_eq Cmhs.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [Cmhs.exec, PairSpec.exec]
  split
  · exact undefinedProgram_outcome t live
  · exact vectorProgram_outcome _ _ _ t cfg checked


theorem gb10_rev32_outcome {real : Type} [SailReal real] (x : Rev32.Fields) (s : State)
    (ready : UserReady Rev32.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Rev32.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := fun _ => [])
    Rev32.decode_eq Rev32.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [Rev32.exec]
  split
  · exact vectorProgram_outcome _ _ _ t cfg checked
  · exact undefinedProgram_outcome t live


theorem gb10_rev64_outcome {real : Type} [SailReal real] (x : Rev64.Fields) (s : State)
    (ready : UserReady Rev64.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Rev64.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := fun _ => [])
    Rev64.decode_eq Rev64.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [Rev64.exec]
  split
  · exact vectorProgram_outcome _ _ _ t cfg checked
  · exact undefinedProgram_outcome t live


theorem gb10_saddl_outcome {real : Type} [SailReal real] (x : Saddl.Fields) (s : State)
    (ready : UserReady Saddl.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Saddl.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := fun _ => [])
    Saddl.decode_eq Saddl.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [Saddl.exec, PairSpec.exec]
  split
  · exact undefinedProgram_outcome t live
  · exact vectorProgram_outcome _ _ _ t cfg checked


theorem gb10_shrn_outcome {real : Type} [SailReal real] (x : Shrn.Fields) (s : State)
    (ready : UserReady Shrn.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Shrn.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := fun _ => [])
    Shrn.decode_eq Shrn.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [Shrn.exec, PairSpec.exec]
  split
  · exact undefinedProgram_outcome t live
  · exact vectorProgram_outcome _ _ _ t cfg checked


theorem gb10_sshll_outcome {real : Type} [SailReal real] (x : Sshll.Fields) (s : State)
    (ready : UserReady Sshll.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Sshll.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := fun _ => [])
    Sshll.decode_eq Sshll.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [Sshll.exec, PairSpec.exec]
  split
  · exact undefinedProgram_outcome t live
  · exact vectorProgram_outcome _ _ _ t cfg checked


theorem gb10_subVector_outcome {real : Type} [SailReal real] (x : SubVector.Fields) (s : State)
    (ready : UserReady SubVector.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (SubVector.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := fun _ => [])
    SubVector.decode_eq SubVector.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [SubVector.exec]
  split
  · exact vectorProgram_outcome _ _ _ t cfg checked
  · exact undefinedProgram_outcome t live


theorem gb10_uadalp_outcome {real : Type} [SailReal real] (x : Uadalp.Fields) (s : State)
    (ready : UserReady Uadalp.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Uadalp.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := fun _ => [])
    Uadalp.decode_eq Uadalp.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [Uadalp.exec, PairSpec.exec]
  split
  · exact undefinedProgram_outcome t live
  · exact vectorProgram_outcome _ _ _ t cfg checked


theorem gb10_uaddlp_outcome {real : Type} [SailReal real] (x : Uaddlp.Fields) (s : State)
    (ready : UserReady Uaddlp.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Uaddlp.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := fun _ => [])
    Uaddlp.decode_eq Uaddlp.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [Uaddlp.exec, PairSpec.exec]
  split
  · exact undefinedProgram_outcome t live
  · exact vectorProgram_outcome _ _ _ t cfg checked


theorem gb10_uaddw_outcome {real : Type} [SailReal real] (x : Uaddw.Fields) (s : State)
    (ready : UserReady Uaddw.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Uaddw.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := fun _ => [])
    Uaddw.decode_eq Uaddw.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [Uaddw.exec, PairSpec.exec]
  split
  · exact undefinedProgram_outcome t live
  · exact vectorProgram_outcome _ _ _ t cfg checked


theorem gb10_umaxv_outcome {real : Type} [SailReal real] (x : Umaxv.Fields) (s : State)
    (ready : UserReady Umaxv.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Umaxv.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := fun _ => [])
    Umaxv.decode_eq Umaxv.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [Umaxv.exec, PairSpec.exec]
  split
  · exact undefinedProgram_outcome t live
  · exact vectorProgram_outcome _ _ _ t cfg checked


theorem gb10_ushl_outcome {real : Type} [SailReal real] (x : Ushl.Fields) (s : State)
    (ready : UserReady Ushl.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Ushl.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := fun _ => [])
    Ushl.decode_eq Ushl.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [Ushl.exec, PairSpec.exec]
  split
  · exact undefinedProgram_outcome t live
  · exact vectorProgram_outcome _ _ _ t cfg checked


theorem gb10_ushrVector_outcome {real : Type} [SailReal real] (x : UshrVector.Fields) (s : State)
    (ready : UserReady UshrVector.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (UshrVector.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := fun _ => [])
    UshrVector.decode_eq UshrVector.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [UshrVector.exec]
  split
  · exact vectorProgram_outcome _ _ _ t cfg checked
  · exact undefinedProgram_outcome t live


theorem gb10_ushrScalar_outcome {real : Type} [SailReal real] (x : UshrScalar.Fields) (s : State)
    (ready : UserReady UshrScalar.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (UshrScalar.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := fun _ => [])
    UshrScalar.decode_eq UshrScalar.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [UshrScalar.exec]
  split
  · exact vectorProgram_outcome _ _ _ t cfg checked
  · exact undefinedProgram_outcome t live


theorem gb10_andVector_outcome {real : Type} [SailReal real] (x : And.Fields) (s : State)
    (ready : UserReady And.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (And.encode x)) s :=
  decodedVector_outcome (decodeSites := fun _ => []) And.decode_eq x s ready phase encoding matched
    (dataSize_legal (And.wide x)) (maskModel_run .and false (And.wide x) (And.dst x) (And.srcN x) (And.srcM x))


theorem gb10_bicRegVector_outcome {real : Type} [SailReal real] (x : BicReg.Fields) (s : State)
    (ready : UserReady BicReg.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (BicReg.encode x)) s :=
  decodedVector_outcome (decodeSites := fun _ => []) BicReg.decode_eq x s ready phase encoding matched
    (dataSize_legal (BicReg.wide x)) (maskModel_run .and true (BicReg.wide x) (BicReg.dst x) (BicReg.srcN x) (BicReg.srcM x))


theorem gb10_orrRegVector_outcome {real : Type} [SailReal real] (x : OrrReg.Fields) (s : State)
    (ready : UserReady OrrReg.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (OrrReg.encode x)) s :=
  decodedVector_outcome (decodeSites := fun _ => []) OrrReg.decode_eq x s ready phase encoding matched
    (dataSize_legal (OrrReg.wide x)) (maskModel_run .or false (OrrReg.wide x) (OrrReg.dst x) (OrrReg.srcN x) (OrrReg.srcM x))


theorem gb10_bifVector_outcome {real : Type} [SailReal real] (x : Bif.Fields) (s : State)
    (ready : UserReady Bif.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Bif.encode x)) s :=
  decodedVector_outcome (decodeSites := fun _ => [4000]) Bif.decode_eq x s ready phase encoding matched
    (dataSize_legal (Bif.wide x)) (bitModel_run .VBitOp_VBIF (Bif.wide x) (Bif.dst x) (Bif.srcN x) (Bif.srcM x))


theorem gb10_bitVector_outcome {real : Type} [SailReal real] (x : Bit.Fields) (s : State)
    (ready : UserReady Bit.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Bit.encode x)) s :=
  decodedVector_outcome (decodeSites := fun _ => [4001]) Bit.decode_eq x s ready phase encoding matched
    (dataSize_legal (Bit.wide x)) (bitModel_run .VBitOp_VBIT (Bit.wide x) (Bit.dst x) (Bit.srcN x) (Bit.srcM x))


theorem gb10_bslVector_outcome {real : Type} [SailReal real] (x : Bsl.Fields) (s : State)
    (ready : UserReady Bsl.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Bsl.encode x)) s :=
  decodedVector_outcome (decodeSites := fun _ => [4002]) Bsl.decode_eq x s ready phase encoding matched
    (dataSize_legal (Bsl.wide x)) (bitModel_run .VBitOp_VBSL (Bsl.wide x) (Bsl.dst x) (Bsl.srcN x) (Bsl.srcM x))


theorem gb10_eorVector_outcome {real : Type} [SailReal real] (x : Eor.Fields) (s : State)
    (ready : UserReady Eor.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Eor.encode x)) s :=
  decodedVector_outcome (decodeSites := fun _ => [4003]) Eor.decode_eq x s ready phase encoding matched
    (dataSize_legal (Eor.wide x)) (bitModel_run .VBitOp_VEOR (Eor.wide x) (Eor.dst x) (Eor.srcN x) (Eor.srcM x))


theorem gb10_notVector_outcome {real : Type} [SailReal real] (x : Not.Fields) (s : State)
    (ready : UserReady Not.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Not.encode x)) s :=
  decodedVector_outcome (decodeSites := fun _ => []) Not.decode_eq x s ready phase encoding matched
    (dataSize_legal (Not.wide x)) (Not.model_run x)


theorem gb10_uzp1_outcome {real : Type} [SailReal real] (x : Uzp1.Fields) (s : State)
    (ready : UserReady Uzp1.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Uzp1.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := fun _ => [])
    Uzp1.decode_eq Uzp1.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [Uzp1.exec]
  split
  · exact vectorProgram_outcome _ _ _ t cfg checked
  · exact undefinedProgram_outcome t live


theorem gb10_ext_outcome {real : Type} [SailReal real] (x : Ext.Fields) (s : State)
    (ready : UserReady Ext.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Ext.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := fun _ => [])
    Ext.decode_eq Ext.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [Ext.exec]
  split
  · exact vectorProgram_outcome _ _ _ t cfg checked
  · exact undefinedProgram_outcome t live


theorem gb10_zip1_outcome {real : Type} [SailReal real] (x : Zip1.Fields) (s : State)
    (ready : UserReady Zip1.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Zip1.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := fun _ => [])
    Zip1.decode_eq Zip1.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [Zip1.exec]
  split
  · exact vectorProgram_outcome _ _ _ t cfg checked
  · exact undefinedProgram_outcome t live


theorem gb10_dupScalar_outcome {real : Type} [SailReal real] (x : DupScalar.Fields) (s : State)
    (ready : UserReady DupScalar.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (DupScalar.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := fun _ => [])
    DupScalar.decode_eq DupScalar.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [DupScalar.exec]
  split
  · exact vectorProgram_outcome _ _ _ t cfg checked
  · exact undefinedProgram_outcome t live


theorem gb10_dupGeneral_outcome {real : Type} [SailReal real] (x : DupGeneral.Fields) (s : State)
    (ready : UserReady DupGeneral.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (DupGeneral.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := fun _ => [])
    DupGeneral.decode_eq DupGeneral.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [DupGeneral.exec]
  split
  · exact vectorProgram_outcome _ _ _ t cfg checked
  · exact undefinedProgram_outcome t live


theorem gb10_insVector_outcome {real : Type} [SailReal real] (x : InsVector.Fields) (s : State)
    (ready : UserReady InsVector.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (InsVector.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := fun _ => [])
    InsVector.decode_eq InsVector.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [InsVector.exec]
  split
  · exact vectorProgram_outcome _ _ _ t cfg checked
  · exact undefinedProgram_outcome t live


theorem gb10_insGeneral_outcome {real : Type} [SailReal real] (x : InsGeneral.Fields) (s : State)
    (ready : UserReady InsGeneral.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (InsGeneral.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := fun _ => [])
    InsGeneral.decode_eq InsGeneral.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [InsGeneral.exec]
  split
  · exact vectorProgram_outcome _ _ _ t cfg checked
  · exact undefinedProgram_outcome t live


theorem gb10_dupVector_outcome {real : Type} [SailReal real] (x : DupVector.Fields) (s : State)
    (ready : UserReady DupVector.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (DupVector.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := fun _ => [])
    DupVector.decode_eq DupVector.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  simp only [DupVector.exec]
  split
  · exact vectorProgram_outcome _ _ _ t cfg checked
  · exact undefinedProgram_outcome t live


theorem gb10_tbl_outcome {real : Type} [SailReal real] (x : Tbl.Fields) (s : State)
    (ready : UserReady Tbl.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Tbl.encode x)) s := by
  apply decodedAdvSimdProgram_outcome (decodeSites := fun _ => [])
    Tbl.decode_eq Tbl.exec_eq x s ready phase encoding matched
  intro t cfg live checked
  exact vectorProgram_outcome _ _ _ t cfg checked



private theorem immediateVector_outcome (dst : Fin 32) (op q : BitVec 1) (cmode : BitVec 4)
    (byte : BitVec 8) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (access : DecoderOutcome (AArch64_CheckFPAdvSIMDEnabled ()) s)
    (phase : CycleExecReady s) : DecoderOutcome (Imm.decodedBody dst op q cmode byte) s := by
  cases selected : Imm.selectOp cmode op q with
  | none =>
    have raised : Imm.decodedBody dst op q cmode byte s = .error (.User (.Error_Undefined ())) s := by
      simp only [Imm.decodedBody, selected]
      rfl
    exact cycleDecodeOutcome_of_undefined raised phase
  | some kind =>
    have checked := vectorResult_outcome (dataSize_legal (q == 1#1))
      (Imm.execute_run kind (q == 1#1) (expanded op cmode byte) dst) s cfg access
    simpa only [Imm.decodedBody, selected] using checked

theorem gb10_movi_outcome {real : Type} [SailReal real] (x : Movi.Fields) (s : State)
    (ready : UserReady Movi.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Movi.encode x)) s := by
  refine gb10_decoderOutcome_atPrefix x s ready phase encoding matched
    (Movi.decode_eq real x s.regs._PC.toNat s ready) ?_
  dsimp only
  intro _
  let after := BtiStep.bumpsState (Movi.preSites x) {s with regs := Register.SEE.set Movi.form.seeIndex s.regs}
  have stable : after.regs = Register.SEE.set Movi.form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have afterPhase := IsaWitness.Std.UserView.Decode.cycleExecReady_sameRegs stable
    (cycleExecReady_see s Movi.form.seeIndex phase)
  exact immediateVector_outcome (Movi.dst x) (Movi.op x) x.q (Movi.cmode x)
    (Movi.byte x) after (ReadyBtiStep.preparedConfig ready _ _)
    (vectorAccess_atPrefix (Movi.preSites x) s ready phase encoding matched) afterPhase


theorem gb10_bicImmVector_outcome {real : Type} [SailReal real] (x : BicImm.Fields) (s : State)
    (ready : UserReady BicImm.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (BicImm.encode x)) s := by
  refine gb10_decoderOutcome_atPrefix x s ready phase encoding matched
    (BicImm.decode_eq real x s.regs._PC.toNat s ready) ?_
  dsimp only
  intro _
  let after := BtiStep.bumpsState (BicImm.preSites x) {s with regs := Register.SEE.set BicImm.form.seeIndex s.regs}
  have stable : after.regs = Register.SEE.set BicImm.form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have afterPhase := IsaWitness.Std.UserView.Decode.cycleExecReady_sameRegs stable
    (cycleExecReady_see s BicImm.form.seeIndex phase)
  exact immediateVector_outcome (BicImm.dst x) (BicImm.op x) x.q (BicImm.cmode x)
    (BicImm.byte x) after (ReadyBtiStep.preparedConfig ready _ _)
    (vectorAccess_atPrefix (BicImm.preSites x) s ready phase encoding matched) afterPhase



private theorem moveProg_outcome (lane : Nat) (dst : BitVec 5) (value : Regs → BitVec 64)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (fp : DecoderOutcome (AArch64_CheckFPEnabled ()) s)
    (simd : DecoderOutcome (AArch64_CheckFPAdvSIMDEnabled ()) s) :
    DecoderOutcome (moveProg lane dst value).run s := by
  let result := GprResult.prog [] dst value
  have ordinary (t : State) (phase : CycleExecReady t) : DecoderOutcome result.run t := by
    have actual : result.run t = .ok () {t with regs := Forms.AddSubShift.writeX64 dst (value t.regs) t.regs} := by
      exact GprResult.run [] dst value t
    exact cycleDecodeOutcome_of_ok actual (cycleExecReady_writeX64 t phase dst (value t.regs))
  by_cases zero : lane = 0
  · have exactRun : (moveProg lane dst value).run s =
        EStateM.bind (AArch64_CheckFPEnabled ()) (fun _ => result.run) s := by
      simpa only [moveProg, zero, ↓reduceIte] using
        (checkFpen_run result s cfg.el0 cfg.noAArch32Above cfg.aa64el0).symm
    exact decoderOutcome_of_eq exactRun (decoderOutcome_bind _ _ s fp fun _ t _ => ordinary t)
  · have exactRun : (moveProg lane dst value).run s =
        EStateM.bind (AArch64_CheckFPAdvSIMDEnabled ()) (fun _ => result.run) s := by
      simpa only [moveProg, zero, ↓reduceIte] using
        (checkAdvSimd_run result s cfg.el0 cfg.noAArch32Above cfg.aa64el0).symm
    exact decoderOutcome_of_eq exactRun (decoderOutcome_bind _ _ s simd fun _ t _ => ordinary t)

theorem gb10_umov_outcome {real : Type} [SailReal real] (x : Umov.Fields) (s : State)
    (ready : UserReady Umov.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Umov.encode x)) s := by

  refine gb10_decoderOutcome_atPrefix (sites := []) x s ready phase encoding matched
    (Umov.decode_eq real x s.regs._PC.toNat s ready) ?_
  dsimp only
  intro _
  let t := BtiStep.bumpsState [] {s with regs := Register.SEE.set Umov.form.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ _
  have live : CycleExecReady t := cycleExecReady_see s Umov.form.seeIndex phase
  have latch : ThisInstrA64 t.regs := by
    have before := thisInstrA64_iff.mp encoding
    exact thisInstrA64_iff.mpr before
  have chip : MatchesChipFull gb10 t.regs := matched
  apply decoderOutcome_of_eq (Umov.exec_eq x t cfg)
  simp only [Umov.exec]
  split
  · exact moveProg_outcome _ _ _ t cfg
      (gb10_fpAccessOutcome t cfg live latch chip) (gb10_advSimdOutcome t cfg live latch chip)
  · exact undefinedProgram_outcome t live


private structure VectorDecodeReadyForm where
  form : Form
  fields : Type
  encode : fields → BitVec 32
  outcome : ∀ (real : Type) [SailReal real] (x : fields) (s : State),
    UserReady form s → CycleExecReady s → ThisInstrA64 s.regs → MatchesChipFull gb10 s.regs →
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (encode x)) s

private def vectorDecodeReadyForm {F : Type} (form : Form) (enc : F → BitVec 32)
    (outcome : ∀ (real : Type) [SailReal real] (x : F) (s : State),
      UserReady form s → CycleExecReady s → ThisInstrA64 s.regs → MatchesChipFull gb10 s.regs →
      DecoderOutcome (__DecodeExecute (real := real) .__A64 (enc x)) s) : VectorDecodeReadyForm :=
  ⟨form, F, enc, outcome⟩

private def vectorDecodeReadyForms : List VectorDecodeReadyForm := [
  vectorDecodeReadyForm AddVector.form AddVector.encode @gb10_addVector_outcome,
  vectorDecodeReadyForm Addv.form Addv.encode @gb10_addv_outcome,
  vectorDecodeReadyForm CmeqReg.form CmeqReg.encode @gb10_cmeqReg_outcome,
  vectorDecodeReadyForm CmeqZero.form CmeqZero.encode @gb10_cmeqZero_outcome,
  vectorDecodeReadyForm CmgeZero.form CmgeZero.encode @gb10_cmgeZero_outcome,
  vectorDecodeReadyForm Cmhi.form Cmhi.encode @gb10_cmhi_outcome,
  vectorDecodeReadyForm CmltZero.form CmltZero.encode @gb10_cmltZero_outcome,
  vectorDecodeReadyForm Cnt.form Cnt.encode @gb10_cnt_outcome,
  vectorDecodeReadyForm ShlVector.form ShlVector.encode @gb10_shlVector_outcome,
  vectorDecodeReadyForm Umaxp.form Umaxp.encode @gb10_umaxp_outcome,
  vectorDecodeReadyForm Ushll.form Ushll.encode @gb10_ushll_outcome,
  vectorDecodeReadyForm Xtn.form Xtn.encode @gb10_xtn_outcome,
  vectorDecodeReadyForm AddpScalar.form AddpScalar.encode @gb10_addpScalar_outcome,
  vectorDecodeReadyForm AddpVector.form AddpVector.encode @gb10_addpVector_outcome,
  vectorDecodeReadyForm CmgeZeroScalar.form CmgeZeroScalar.encode @gb10_cmgeZeroScalar_outcome,
  vectorDecodeReadyForm Cmhs.form Cmhs.encode @gb10_cmhs_outcome,
  vectorDecodeReadyForm Rev32.form Rev32.encode @gb10_rev32_outcome,
  vectorDecodeReadyForm Rev64.form Rev64.encode @gb10_rev64_outcome,
  vectorDecodeReadyForm Saddl.form Saddl.encode @gb10_saddl_outcome,
  vectorDecodeReadyForm Shrn.form Shrn.encode @gb10_shrn_outcome,
  vectorDecodeReadyForm Sshll.form Sshll.encode @gb10_sshll_outcome,
  vectorDecodeReadyForm SubVector.form SubVector.encode @gb10_subVector_outcome,
  vectorDecodeReadyForm Uadalp.form Uadalp.encode @gb10_uadalp_outcome,
  vectorDecodeReadyForm Uaddlp.form Uaddlp.encode @gb10_uaddlp_outcome,
  vectorDecodeReadyForm Uaddw.form Uaddw.encode @gb10_uaddw_outcome,
  vectorDecodeReadyForm Umaxv.form Umaxv.encode @gb10_umaxv_outcome,
  vectorDecodeReadyForm Ushl.form Ushl.encode @gb10_ushl_outcome,
  vectorDecodeReadyForm UshrVector.form UshrVector.encode @gb10_ushrVector_outcome,
  vectorDecodeReadyForm UshrScalar.form UshrScalar.encode @gb10_ushrScalar_outcome,
  vectorDecodeReadyForm And.form And.encode @gb10_andVector_outcome,
  vectorDecodeReadyForm BicReg.form BicReg.encode @gb10_bicRegVector_outcome,
  vectorDecodeReadyForm OrrReg.form OrrReg.encode @gb10_orrRegVector_outcome,
  vectorDecodeReadyForm Bif.form Bif.encode @gb10_bifVector_outcome,
  vectorDecodeReadyForm Bit.form Bit.encode @gb10_bitVector_outcome,
  vectorDecodeReadyForm Bsl.form Bsl.encode @gb10_bslVector_outcome,
  vectorDecodeReadyForm Eor.form Eor.encode @gb10_eorVector_outcome,
  vectorDecodeReadyForm Not.form Not.encode @gb10_notVector_outcome,
  vectorDecodeReadyForm Uzp1.form Uzp1.encode @gb10_uzp1_outcome,
  vectorDecodeReadyForm Ext.form Ext.encode @gb10_ext_outcome,
  vectorDecodeReadyForm Zip1.form Zip1.encode @gb10_zip1_outcome,
  vectorDecodeReadyForm DupScalar.form DupScalar.encode @gb10_dupScalar_outcome,
  vectorDecodeReadyForm DupGeneral.form DupGeneral.encode @gb10_dupGeneral_outcome,
  vectorDecodeReadyForm InsVector.form InsVector.encode @gb10_insVector_outcome,
  vectorDecodeReadyForm InsGeneral.form InsGeneral.encode @gb10_insGeneral_outcome,
  vectorDecodeReadyForm DupVector.form DupVector.encode @gb10_dupVector_outcome,
  vectorDecodeReadyForm Tbl.form Tbl.encode @gb10_tbl_outcome,
  vectorDecodeReadyForm Movi.form Movi.encode @gb10_movi_outcome,
  vectorDecodeReadyForm BicImm.form BicImm.encode @gb10_bicImmVector_outcome,
  vectorDecodeReadyForm Umov.form Umov.encode @gb10_umov_outcome
]

def gb10VectorReadyForms : List Form := vectorDecodeReadyForms.map (·.form)

theorem gb10VectorReadyForms_length : gb10VectorReadyForms.length = 49 := by
  unfold gb10VectorReadyForms vectorDecodeReadyForms
  rfl

/-- The selected form's fields encode the word recorded by the actual instruction setup. -/
def gb10VectorDecodeSelected (s : State) : Prop :=
  ∃ row ∈ vectorDecodeReadyForms, ∃ x : row.fields,
    row.encode x = Register.«__ThisInstr».get s.regs ∧ UserReady row.form s ∧ MatchesChipFull gb10 s.regs

theorem gb10_selectedVectorDecodeOutcome {real : Type} [SailReal real] (s : State)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (selected : gb10VectorDecodeSelected s) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)) s := by
  obtain ⟨row, _, x, word, ready, matched⟩ := selected
  rw [← word]
  exact row.outcome real x s ready phase latch matched


end IsaWitness.Chip.GB10
end
