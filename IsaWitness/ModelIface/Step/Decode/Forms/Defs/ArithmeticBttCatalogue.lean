/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeCatalogue
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarBtt
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.VectorBtt
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.SimdShiftDecodeBtt
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Forms.VectorArithmetic IsaWitness.Std.Forms.VectorLogical
open IsaWitness.Std.Forms.VectorPermute IsaWitness.Std.Forms.VectorTransfer

namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false

/-- Exact advanced SIMD access entry at the decoder prefix. -/
abbrev BranchAdvSimdScope (context : State → Prop) : Prop :=
  ∀ {form : Form} (sites : List Nat) (s : State), UserReady form s →
    Debug.Off s → ThisInstrA64 s.regs → context s →
    AdvSimdAccessEdge
        (BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs})

@[expose] def scalarArithmeticBranchForm {context : State → Prop} (bti : BranchBtiScope context)
    {F : Type} (form : Form) (enc : F → BitVec 32) (sites : List Nat)
    (keeps : ∀ (real : Type) [SailReal real] (x : F) (s : State), UserReady form s →
      StepReady s → TakenBtiEdge
        (BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}) →
      KeepsBtt (__DecodeExecute (real := real) .__A64 (enc x)) s) : BranchDecodeForm context where
  form := form
  fields := F
  encode := enc
  cfg _ _ := True
  keeps real _ _ x s ready step latch matched _ :=
    keeps real x s ready step (bti sites s ready step.off latch matched)

@[expose] def vectorArithmeticBranchForm {context : State → Prop}
    (bti : BranchBtiScope context) (simd : BranchAdvSimdScope context) {F : Type} (form : Form)
        (enc : F → BitVec 32) (sites : F → List Nat)
    (keeps : ∀ (real : Type) [SailReal real] (x : F) (s : State), UserReady form s →
      StepReady s → AdvSimdAccessEdge
        (BtiStep.bumpsState (sites x) {s with regs := Register.SEE.set form.seeIndex s.regs}) →
      TakenBtiEdge
        (BtiStep.bumpsState (sites x) {s with regs := Register.SEE.set form.seeIndex s.regs}) →
      KeepsBtt (__DecodeExecute (real := real) .__A64 (enc x)) s) : BranchDecodeForm context where
  form := form
  fields := F
  encode := enc
  cfg _ _ := True
  keeps real _ _ x s ready step latch matched _ :=
    keeps real x s ready step
      (simd (sites x) s ready step.off latch matched)
      (bti (sites x) s ready step.off latch matched)

/-- Concrete scalar and vector arithmetic rows for the selected decoder. -/
@[expose] def arithmeticBranchForms {context : State → Prop}
    (bti : BranchBtiScope context) (simd : BranchAdvSimdScope context) : List
        (BranchDecodeForm context) :=
      [
  scalarArithmeticBranchForm bti Forms.LogicalImm.And.form Forms.LogicalImm.And.encode
      [3944, 3945, 3946] @andImm_btt,
  scalarArithmeticBranchForm bti Forms.Bitfield.Bfm.form Forms.Bitfield.Bfm.encode
      [3977, 3978, 3979, 3980] @bfm_btt,
  scalarArithmeticBranchForm bti Forms.Bitfield.Ubfm.form Forms.Bitfield.Ubfm.encode
      [3985, 3986, 3987, 3988] @ubfm_btt,
  scalarArithmeticBranchForm bti Forms.LogicalImm.Ands.form Forms.LogicalImm.Ands.encode
      [3947, 3948, 3949] @andsImm_btt,
  scalarArithmeticBranchForm bti Forms.LogicalImm.Eor.form Forms.LogicalImm.Eor.encode
      [3950, 3951, 3952] @eorImm_btt,
  scalarArithmeticBranchForm bti Forms.LogicalImm.Orr.form Forms.LogicalImm.Orr.encode
      [3953, 3954, 3955] @orrImm_btt,
  scalarArithmeticBranchForm bti Forms.Bitfield.Sbfm.form Forms.Bitfield.Sbfm.encode
      [3981, 3982, 3983, 3984] @sbfm_btt,
  scalarArithmeticBranchForm bti Forms.Divide.Sdiv.form Forms.Divide.Sdiv.encode [] @sdiv_btt,
  scalarArithmeticBranchForm bti Forms.Divide.Udiv.form Forms.Divide.Udiv.encode [] @udiv_btt,
  scalarArithmeticBranchForm bti Forms.AddSubImm.Add.form Forms.AddSubImm.Add.encode [3924]
      @addImm_btt,
  scalarArithmeticBranchForm bti Forms.AddSubImm.Adds.form Forms.AddSubImm.Adds.encode [3925]
      @addsImm_btt,
  scalarArithmeticBranchForm bti Forms.AddSubImm.Sub.form Forms.AddSubImm.Sub.encode [3926]
      @subImm_btt,
  scalarArithmeticBranchForm bti Forms.AddSubImm.Subs.form Forms.AddSubImm.Subs.encode [3927]
      @subsImm_btt,
  scalarArithmeticBranchForm bti Forms.AddSubShift.Add.form Forms.AddSubShift.Add.encode []
      @addShift_btt,
  scalarArithmeticBranchForm bti Forms.AddSubShift.Adds.form Forms.AddSubShift.Adds.encode []
      @addsShift_btt,
  scalarArithmeticBranchForm bti Forms.AddSubShift.Sub.form Forms.AddSubShift.Sub.encode []
      @subShift_btt,
  scalarArithmeticBranchForm bti Forms.AddSubShift.Subs.form Forms.AddSubShift.Subs.encode []
      @subsShift_btt,
  scalarArithmeticBranchForm bti Forms.MoveWide.Movk.form Forms.MoveWide.Movk.encode [4659]
      @movk_btt,
  scalarArithmeticBranchForm bti Forms.MoveWide.Movz.form Forms.MoveWide.Movz.encode [4661]
      @movz_btt,
  scalarArithmeticBranchForm bti Forms.LogicalShift.And.form Forms.LogicalShift.And.encode
      [3958, 3959] @andShift_btt,
  scalarArithmeticBranchForm bti Forms.LogicalShift.Orr.form Forms.LogicalShift.Orr.encode
      [3972, 3973] @orrShift_btt,
  scalarArithmeticBranchForm bti Forms.Multiply.Madd.form Forms.Multiply.Madd.encode [] @madd_btt,
  scalarArithmeticBranchForm bti Forms.Multiply.Umaddl.form Forms.Multiply.Umaddl.encode []
      @umaddl_btt,
  scalarArithmeticBranchForm bti Forms.LogicalShift.Ands.form Forms.LogicalShift.Ands.encode
      [3960, 3961] @andsShift_btt,
  scalarArithmeticBranchForm bti Forms.LogicalShift.Bic.form Forms.LogicalShift.Bic.encode
      [3962, 3963] @bicShift_btt,
  scalarArithmeticBranchForm bti Forms.LogicalShift.Bics.form Forms.LogicalShift.Bics.encode
      [3964, 3965] @bicsShift_btt,
  scalarArithmeticBranchForm bti Forms.LogicalShift.Eon.form Forms.LogicalShift.Eon.encode
      [3966, 3967] @eonShift_btt,
  scalarArithmeticBranchForm bti Forms.LogicalShift.Eor.form Forms.LogicalShift.Eor.encode
      [3968, 3969] @eorShift_btt,
  scalarArithmeticBranchForm bti Forms.LogicalShift.Orn.form Forms.LogicalShift.Orn.encode
      [3970, 3971] @ornShift_btt,
  scalarArithmeticBranchForm bti Forms.MoveWide.Movn.form Forms.MoveWide.Movn.encode [4660]
      @movn_btt,
  scalarArithmeticBranchForm bti Forms.Reversal.Rbit.form Forms.Reversal.Rbit.encode [] @rbit_btt,
  scalarArithmeticBranchForm bti Forms.Reversal.Rev.form Forms.Reversal.Rev.encode [] @rev_btt,
  scalarArithmeticBranchForm bti Forms.Reversal.Rev16.form Forms.Reversal.Rev16.encode []
      @rev16_btt,
  scalarArithmeticBranchForm bti Forms.AddSubCarry.Adcs.form Forms.AddSubCarry.Adcs.encode []
      @adcs_btt,
  scalarArithmeticBranchForm bti Forms.AddSubCarry.Adc.form Forms.AddSubCarry.Adc.encode []
      @adc_btt,
  scalarArithmeticBranchForm bti Forms.AddSubCarry.Sbc.form Forms.AddSubCarry.Sbc.encode []
      @sbc_btt,
  scalarArithmeticBranchForm bti Forms.AddSubCarry.Sbcs.form Forms.AddSubCarry.Sbcs.encode []
      @sbcs_btt,
  scalarArithmeticBranchForm bti Forms.AddSubExtend.Add.form Forms.AddSubExtend.Add.encode []
      @add_btt,
  scalarArithmeticBranchForm bti Forms.AddSubExtend.Sub.form Forms.AddSubExtend.Sub.encode []
      @sub_btt,
  scalarArithmeticBranchForm bti Forms.AddSubExtend.Subs.form Forms.AddSubExtend.Subs.encode []
      @subs_btt,
  scalarArithmeticBranchForm bti Forms.AddressRelative.Adr.form Forms.AddressRelative.Adr.encode
      [3940] @adr_btt,
  scalarArithmeticBranchForm bti Forms.AddressRelative.Adrp.form Forms.AddressRelative.Adrp.encode
      [3941] @adrp_btt,
  scalarArithmeticBranchForm bti Forms.Conditional.CcmpImm.form Forms.Conditional.CcmpImm.encode []
      @ccmpImm_btt,
  scalarArithmeticBranchForm bti Forms.Conditional.CcmpReg.form Forms.Conditional.CcmpReg.encode []
      @ccmpReg_btt,
  scalarArithmeticBranchForm bti Forms.Conditional.Csel.form Forms.Conditional.Csel.encode []
      @csel_btt,
  scalarArithmeticBranchForm bti Forms.Conditional.Csinc.form Forms.Conditional.Csinc.encode []
      @csinc_btt,
  scalarArithmeticBranchForm bti Forms.Conditional.Csinv.form Forms.Conditional.Csinv.encode []
      @csinv_btt,
  scalarArithmeticBranchForm bti Forms.Conditional.Csneg.form Forms.Conditional.Csneg.encode []
      @csneg_btt,
  scalarArithmeticBranchForm bti Forms.Conditional.CcmnImm.form Forms.Conditional.CcmnImm.encode []
      @ccmnImm_btt,
  scalarArithmeticBranchForm bti Forms.Extract.Extr.form Forms.Extract.Extr.encode [] @extr_btt,
  scalarArithmeticBranchForm bti Forms.LeadingCount.Clz.form Forms.LeadingCount.Clz.encode []
      @clz_btt,
  scalarArithmeticBranchForm bti Forms.Multiply.Msub.form Forms.Multiply.Msub.encode [] @msub_btt,
  scalarArithmeticBranchForm bti Forms.Multiply.Smulh.form Forms.Multiply.Smulh.encode []
      @smulh_btt,
  scalarArithmeticBranchForm bti Forms.Multiply.Umulh.form Forms.Multiply.Umulh.encode []
      @umulh_btt,
  scalarArithmeticBranchForm bti Forms.Multiply.Smaddl.form Forms.Multiply.Smaddl.encode []
      @smaddl_btt,
  scalarArithmeticBranchForm bti Forms.MultiplySubLong.Umsubl.form
      Forms.MultiplySubLong.Umsubl.encode [] @umsubl_btt,
  scalarArithmeticBranchForm bti Forms.VariableShift.Lslv.form Forms.VariableShift.Lslv.encode []
      @lslv_btt,
  scalarArithmeticBranchForm bti Forms.VariableShift.Lsrv.form Forms.VariableShift.Lsrv.encode []
      @lsrv_btt,
  scalarArithmeticBranchForm bti Forms.VariableShift.Asrv.form Forms.VariableShift.Asrv.encode []
      @asrv_btt,
  scalarArithmeticBranchForm bti Forms.VariableShift.Rorv.form Forms.VariableShift.Rorv.encode []
      @rorv_btt,
  vectorArithmeticBranchForm bti simd AddVector.form AddVector.encode (fun _ => []) @addVector_btt,
  vectorArithmeticBranchForm bti simd Addv.form Addv.encode (fun _ => []) @addv_btt,
  vectorArithmeticBranchForm bti simd CmeqReg.form CmeqReg.encode (CmeqReg.decodeSites)
      @cmeqReg_btt,
  vectorArithmeticBranchForm bti simd CmeqZero.form CmeqZero.encode (CmeqZero.decodeSites)
      @cmeqZero_btt,
  vectorArithmeticBranchForm bti simd CmgeZero.form CmgeZero.encode (CmgeZero.decodeSites)
      @cmgeZero_btt,
  vectorArithmeticBranchForm bti simd Cmhi.form Cmhi.encode (Cmhi.decodeSites) @cmhi_btt,
  vectorArithmeticBranchForm bti simd CmltZero.form CmltZero.encode (CmltZero.decodeSites)
      @cmltZero_btt,
  vectorArithmeticBranchForm bti simd Cnt.form Cnt.encode (fun _ => []) @cnt_btt,
  vectorArithmeticBranchForm bti simd Umaxp.form Umaxp.encode (fun _ => []) @umaxp_btt,
  vectorArithmeticBranchForm bti simd Xtn.form Xtn.encode (fun _ => []) @xtn_btt,
  vectorArithmeticBranchForm bti simd AddpScalar.form AddpScalar.encode (fun _ => [])
      @addpScalar_btt,
  vectorArithmeticBranchForm bti simd AddpVector.form AddpVector.encode (fun _ => [])
      @addpVector_btt,
  vectorArithmeticBranchForm bti simd CmgeZeroScalar.form CmgeZeroScalar.encode
      (CmgeZeroScalar.decodeSites) @cmgeZeroScalar_btt,
  vectorArithmeticBranchForm bti simd Cmhs.form Cmhs.encode (Cmhs.decodeSites) @cmhs_btt,
  vectorArithmeticBranchForm bti simd Rev32.form Rev32.encode (fun _ => []) @rev32_btt,
  vectorArithmeticBranchForm bti simd Rev64.form Rev64.encode (fun _ => []) @rev64_btt,
  vectorArithmeticBranchForm bti simd Saddl.form Saddl.encode (fun _ => []) @saddl_btt,
  vectorArithmeticBranchForm bti simd SubVector.form SubVector.encode (fun _ => []) @subVector_btt,
  vectorArithmeticBranchForm bti simd Uadalp.form Uadalp.encode (fun _ => []) @uadalp_btt,
  vectorArithmeticBranchForm bti simd Uaddlp.form Uaddlp.encode (fun _ => []) @uaddlp_btt,
  vectorArithmeticBranchForm bti simd Uaddw.form Uaddw.encode (fun _ => []) @uaddw_btt,
  vectorArithmeticBranchForm bti simd Umaxv.form Umaxv.encode (fun _ => []) @umaxv_btt,
  vectorArithmeticBranchForm bti simd Ushl.form Ushl.encode (fun _ => []) @ushl_btt,
  vectorArithmeticBranchForm bti simd And.form And.encode (fun _ => []) @andVector_btt,
  vectorArithmeticBranchForm bti simd BicReg.form BicReg.encode (fun _ => []) @bicRegVector_btt,
  vectorArithmeticBranchForm bti simd OrrReg.form OrrReg.encode (fun _ => []) @orrRegVector_btt,
  vectorArithmeticBranchForm bti simd Bif.form Bif.encode (fun _ => [4000]) @bifVector_btt,
  vectorArithmeticBranchForm bti simd Bit.form Bit.encode (fun _ => [4001]) @bitVector_btt,
  vectorArithmeticBranchForm bti simd Bsl.form Bsl.encode (fun _ => [4002]) @bslVector_btt,
  vectorArithmeticBranchForm bti simd Eor.form Eor.encode (fun _ => [4003]) @eorVector_btt,
  vectorArithmeticBranchForm bti simd Not.form Not.encode (fun _ => []) @notVector_btt,
  vectorArithmeticBranchForm bti simd Uzp1.form Uzp1.encode (fun _ => []) @uzp1_btt,
  vectorArithmeticBranchForm bti simd Ext.form Ext.encode (fun _ => []) @ext_btt,
  vectorArithmeticBranchForm bti simd Zip1.form Zip1.encode (fun _ => []) @zip1_btt,
  vectorArithmeticBranchForm bti simd DupScalar.form DupScalar.encode (fun _ => []) @dupScalar_btt,
  vectorArithmeticBranchForm bti simd DupGeneral.form DupGeneral.encode (fun _ => [])
      @dupGeneral_btt,
  vectorArithmeticBranchForm bti simd InsVector.form InsVector.encode (fun _ => []) @insVector_btt,
  vectorArithmeticBranchForm bti simd InsGeneral.form InsGeneral.encode (fun _ => [])
      @insGeneral_btt,
  vectorArithmeticBranchForm bti simd DupVector.form DupVector.encode (fun _ => []) @dupVector_btt,
  vectorArithmeticBranchForm bti simd Tbl.form Tbl.encode (fun _ => []) @tbl_btt,
  vectorArithmeticBranchForm bti simd Umov.form Umov.encode (fun _ => []) @umov_btt,
  vectorArithmeticBranchForm bti simd Movi.form Movi.encode (Movi.preSites)
      (fun real _ x s ready step access taken => movi_btt (real := real) x s ready step (fun _ => access) taken),
  vectorArithmeticBranchForm bti simd BicImm.form BicImm.encode (BicImm.preSites)
      (fun real _ x s ready step access taken => bicImmVector_btt (real := real) x s ready step (fun _ => access) taken),
  vectorArithmeticBranchForm bti simd ShlVector.form ShlVector.encode (fun _ => [])
      (fun real _ x s ready step access taken => shlVector_btt (real := real) x s ready step step.off access taken),
  vectorArithmeticBranchForm bti simd Shrn.form Shrn.encode (fun _ => [])
      (fun real _ x s ready step access taken => shrn_btt (real := real) x s ready step step.off access taken),
  vectorArithmeticBranchForm bti simd Sshll.form Sshll.encode (fun _ => [])
      (fun real _ x s ready step access taken => sshll_btt (real := real) x s ready step step.off access taken),
  vectorArithmeticBranchForm bti simd Ushll.form Ushll.encode (fun _ => [])
      (fun real _ x s ready step access taken => ushll_btt (real := real) x s ready step step.off access taken),
  vectorArithmeticBranchForm bti simd UshrScalar.form UshrScalar.encode (fun _ => [])
      (fun real _ x s ready step access taken => ushrScalar_btt (real := real) x s ready step step.off access taken),
  vectorArithmeticBranchForm bti simd UshrVector.form UshrVector.encode (fun _ => [])
      (fun real _ x s ready step access taken => ushrVector_btt (real := real) x s ready step step.off access taken)
]

end IsaWitness.Std.UserView.Decode
end
