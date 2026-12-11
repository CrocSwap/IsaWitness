/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SveCntdOutcome
public import IsaWitness.Chip.GB10.ReleaseOutcomeSelection
public import IsaWitness.Chip.GB10.ReleaseSystemOutcome
public import IsaWitness.Chip.GB10.ReleaseFpArithmeticOutcome
public import IsaWitness.Chip.GB10.ReleaseFpCompareOutcome
public import IsaWitness.Chip.GB10.ReleaseFpConvertOutcome
public import IsaWitness.Chip.GB10.ReleaseFpMoveOutcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady

public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.Branch IsaWitness.Std.Forms.System IsaWitness.Std.Forms.ScalarFP

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

private def ofDecoderOutcome {F : Type} (form : Form) (encode : F → BitVec 32)
    (outcome : ∀ (real : Type) [SailReal real] [SailReal.Laws real] (x : F) (s : State),
      UserReady form s → CycleExecReady s → ThisInstrA64 s.regs → MatchesChipFull gb10 s.regs →
      DecoderOutcome (__DecodeExecute (real := real) .__A64 (encode x)) s) : ReleaseOutcomeForm where
  form := form
  fields := F
  encode := encode
  side := fun real _ Extra x s => SelectedExtraAt (real := real) Extra (encode x) s
  outcome := by
    intro real inst laws Extra x s ready phase latch matched word side
    dsimp only
    rw [← word]
    have checked := outcome real x s ready phase latch matched
    exact selectedExtraAt_combine ⟨checked.1, checked.2.2⟩ side

noncomputable def releasePlainOutcomeRows : List ReleaseOutcomeForm := [
  ofDecoderOutcome Dmb.form Dmb.encode (fun real inst _ => @gb10_dmb_outcome real inst),
  ofDecoderOutcome BTI.form BTI.encode (fun real inst _ => @gb10_bti_outcome real inst),
  ofDecoderOutcome Brk.form Brk.encode (fun real inst _ => @gb10_brk_outcome real inst),
  ofDecoderOutcome Fadd.form Fadd.encode @gb10_fadd_outcome,
  ofDecoderOutcome Fsub.form Fsub.encode @gb10_fsub_outcome,
  ofDecoderOutcome Fmul.form Fmul.encode @gb10_fmul_outcome,
  ofDecoderOutcome Fdiv.form Fdiv.encode @gb10_fdiv_outcome,
  ofDecoderOutcome Fmadd.form Fmadd.encode @gb10_fmadd_outcome,
  ofDecoderOutcome Fabs.form Fabs.encode (fun real inst _ => @gb10_fabs_outcome real inst),
  ofDecoderOutcome Fneg.form Fneg.encode (fun real inst _ => @gb10_fneg_outcome real inst),
  ofDecoderOutcome Fcmp.form Fcmp.encode (fun real inst _ => @gb10_fcmp_outcome real inst),
  ofDecoderOutcome Fcmpe.form Fcmpe.encode (fun real inst _ => @gb10_fcmpe_outcome real inst),
  ofDecoderOutcome Fccmp.form Fccmp.encode (fun real inst _ => @gb10_fccmp_outcome real inst),
  ofDecoderOutcome Fcvt.form Fcvt.encode @gb10_fcvt_outcome,
  ofDecoderOutcome Scvtf.form Scvtf.encode @gb10_scvtf_outcome,
  ofDecoderOutcome Ucvtf.form Ucvtf.encode @gb10_ucvtf_outcome,
  ofDecoderOutcome Fcvtzs.form Fcvtzs.encode @gb10_fcvtzs_outcome,
  ofDecoderOutcome Fcvtzu.form Fcvtzu.encode @gb10_fcvtzu_outcome,
  ofDecoderOutcome Fmov.form Fmov.encode (fun real inst _ => @gb10_fmov_outcome real inst),
  ofDecoderOutcome Fcsel.form Fcsel.encode (fun real inst _ => @gb10_fcsel_outcome real inst),
  ofDecoderOutcome FmovImm.form FmovImm.encode (fun real inst _ => @gb10_fmovImm_outcome real inst),
  ofDecoderOutcome FmovGen.form FmovGen.encode @gb10_fmovGen_outcome,
  ofDecoderOutcome Forms.Sve.Cntd.form Forms.Sve.Cntd.encode (fun real inst _ => @gb10_cntd_outcome real inst)
]

end IsaWitness.Chip.GB10
end

