/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Schema.Defs
public import IsaWitness.Std.Forms.AddSubImm.Bundle
public import IsaWitness.Std.Forms.AddSubCarry.Bundle
public import IsaWitness.Std.Forms.AddSubExtend.Bundle
public import IsaWitness.Std.Forms.AddSubShift.Bundle
public import IsaWitness.Std.Forms.AddressRelative.Bundle
public import IsaWitness.Std.Forms.Bitfield.Bundle
public import IsaWitness.Std.Forms.Branch.Bundle
public import IsaWitness.Std.Forms.Conditional.Bundle
public import IsaWitness.Std.Forms.Crc.Bundle
public import IsaWitness.Std.Forms.Crypto.Bundle
public import IsaWitness.Std.Forms.Cssc.Bundle
public import IsaWitness.Std.Forms.Divide.Bundle
public import IsaWitness.Std.Forms.Extract.Bundle
public import IsaWitness.Std.Forms.FlagManipulate.Bundle
public import IsaWitness.Std.Forms.FlagManipulate.Fixed
public import IsaWitness.Std.Forms.IntegerPac.Autda
public import IsaWitness.Std.Forms.IntegerPac.Autdb
public import IsaWitness.Std.Forms.IntegerPac.Autia
public import IsaWitness.Std.Forms.IntegerPac.Autib
public import IsaWitness.Std.Forms.IntegerPac.Pacda
public import IsaWitness.Std.Forms.IntegerPac.Pacdb
public import IsaWitness.Std.Forms.IntegerPac.Pacga
public import IsaWitness.Std.Forms.IntegerPac.Pacia
public import IsaWitness.Std.Forms.IntegerPac.Pacib
public import IsaWitness.Std.Forms.IntegerPac.Xpac
public import IsaWitness.Std.Forms.LeadingCount.Bundle
public import IsaWitness.Std.Forms.LoadStore.Atomic.Bundle.CAS
public import IsaWitness.Std.Forms.LoadStore.Atomic.Bundle.CASB
public import IsaWitness.Std.Forms.LoadStore.Atomic.Bundle.CASH
public import IsaWitness.Std.Forms.LoadStore.Atomic.Bundle.LDADD
public import IsaWitness.Std.Forms.LoadStore.Atomic.Bundle.LDADDB
public import IsaWitness.Std.Forms.LoadStore.Atomic.Bundle.LDADDH
public import IsaWitness.Std.Forms.LoadStore.Atomic.Bundle.LDCLR
public import IsaWitness.Std.Forms.LoadStore.Atomic.Bundle.LDCLRB
public import IsaWitness.Std.Forms.LoadStore.Atomic.Bundle.LDCLRH
public import IsaWitness.Std.Forms.LoadStore.Atomic.Bundle.LDCLRP
public import IsaWitness.Std.Forms.LoadStore.Atomic.Bundle.LDEOR
public import IsaWitness.Std.Forms.LoadStore.Atomic.Bundle.LDEORB
public import IsaWitness.Std.Forms.LoadStore.Atomic.Bundle.LDEORH
public import IsaWitness.Std.Forms.LoadStore.Atomic.Bundle.LDSET
public import IsaWitness.Std.Forms.LoadStore.Atomic.Bundle.LDSETB
public import IsaWitness.Std.Forms.LoadStore.Atomic.Bundle.LDSETH
public import IsaWitness.Std.Forms.LoadStore.Atomic.Bundle.LDSETP
public import IsaWitness.Std.Forms.LoadStore.Atomic.Bundle.LDSMAX
public import IsaWitness.Std.Forms.LoadStore.Atomic.Bundle.LDSMAXB
public import IsaWitness.Std.Forms.LoadStore.Atomic.Bundle.LDSMAXH
public import IsaWitness.Std.Forms.LoadStore.Atomic.Bundle.LDSMIN
public import IsaWitness.Std.Forms.LoadStore.Atomic.Bundle.LDSMINB
public import IsaWitness.Std.Forms.LoadStore.Atomic.Bundle.LDSMINH
public import IsaWitness.Std.Forms.LoadStore.Atomic.Bundle.LDUMAX
public import IsaWitness.Std.Forms.LoadStore.Atomic.Bundle.LDUMAXB
public import IsaWitness.Std.Forms.LoadStore.Atomic.Bundle.LDUMAXH
public import IsaWitness.Std.Forms.LoadStore.Atomic.Bundle.LDUMIN
public import IsaWitness.Std.Forms.LoadStore.Atomic.Bundle.LDUMINB
public import IsaWitness.Std.Forms.LoadStore.Atomic.Bundle.LDUMINH
public import IsaWitness.Std.Forms.LoadStore.Atomic.Bundle.SWP
public import IsaWitness.Std.Forms.LoadStore.Atomic.Bundle.SWPB
public import IsaWitness.Std.Forms.LoadStore.Atomic.Bundle.SWPH
public import IsaWitness.Std.Forms.LoadStore.Atomic.Bundle.SWPP
public import IsaWitness.Std.Forms.LoadStore.Exclusive.Bundle.LDAXP
public import IsaWitness.Std.Forms.LoadStore.Exclusive.Bundle.LDAXR
public import IsaWitness.Std.Forms.LoadStore.Exclusive.Bundle.LDAXRB
public import IsaWitness.Std.Forms.LoadStore.Exclusive.Bundle.LDAXRH
public import IsaWitness.Std.Forms.LoadStore.Exclusive.Bundle.LDXP
public import IsaWitness.Std.Forms.LoadStore.Exclusive.Bundle.LDXR
public import IsaWitness.Std.Forms.LoadStore.Exclusive.Bundle.LDXRB
public import IsaWitness.Std.Forms.LoadStore.Exclusive.Bundle.LDXRH
public import IsaWitness.Std.Forms.LoadStore.Exclusive.Bundle.STLXP
public import IsaWitness.Std.Forms.LoadStore.Exclusive.Bundle.STLXR
public import IsaWitness.Std.Forms.LoadStore.Exclusive.Bundle.STLXRB
public import IsaWitness.Std.Forms.LoadStore.Exclusive.Bundle.STLXRH
public import IsaWitness.Std.Forms.LoadStore.Exclusive.Bundle.STXP
public import IsaWitness.Std.Forms.LoadStore.Exclusive.Bundle.STXR
public import IsaWitness.Std.Forms.LoadStore.Exclusive.Bundle.STXRB
public import IsaWitness.Std.Forms.LoadStore.Exclusive.Bundle.STXRH
public import IsaWitness.Std.Forms.LoadStore.Index.LdrPost
public import IsaWitness.Std.Forms.LoadStore.Index.LdrPre
public import IsaWitness.Std.Forms.LoadStore.Index.LdrbPost
public import IsaWitness.Std.Forms.LoadStore.Index.LdrbPre
public import IsaWitness.Std.Forms.LoadStore.Index.LdrhPost
public import IsaWitness.Std.Forms.LoadStore.Index.LdrhPre
public import IsaWitness.Std.Forms.LoadStore.Index.LdrsbPost
public import IsaWitness.Std.Forms.LoadStore.Index.LdrsbPre
public import IsaWitness.Std.Forms.LoadStore.Index.LdrshPost
public import IsaWitness.Std.Forms.LoadStore.Index.LdrshPre
public import IsaWitness.Std.Forms.LoadStore.Index.LdrswPost
public import IsaWitness.Std.Forms.LoadStore.Index.LdrswPre
public import IsaWitness.Std.Forms.LoadStore.Index.StrPost
public import IsaWitness.Std.Forms.LoadStore.Index.StrPre
public import IsaWitness.Std.Forms.LoadStore.Index.StrbPost
public import IsaWitness.Std.Forms.LoadStore.Index.StrbPre
public import IsaWitness.Std.Forms.LoadStore.Index.StrhPost
public import IsaWitness.Std.Forms.LoadStore.Index.StrhPre
public import IsaWitness.Std.Forms.LoadStore.LS64.Ld64b
public import IsaWitness.Std.Forms.LoadStore.LS64.St64b
public import IsaWitness.Std.Forms.LoadStore.LS64.St64bv
public import IsaWitness.Std.Forms.LoadStore.LS64.St64bv0
public import IsaWitness.Std.Forms.LoadStore.Ldra
public import IsaWitness.Std.Forms.LoadStore.Literal.Ldr
public import IsaWitness.Std.Forms.LoadStore.Literal.Ldrsw
public import IsaWitness.Std.Forms.LoadStore.Literal.Prfm
public import IsaWitness.Std.Forms.LoadStore.Ordered.Bundle
public import IsaWitness.Std.Forms.LoadStore.Pair.Ldnp
public import IsaWitness.Std.Forms.LoadStore.Pair.LdpOffset
public import IsaWitness.Std.Forms.LoadStore.Pair.LdpPost
public import IsaWitness.Std.Forms.LoadStore.Pair.LdpPre
public import IsaWitness.Std.Forms.LoadStore.Pair.LdpswOffset
public import IsaWitness.Std.Forms.LoadStore.Pair.LdpswPost
public import IsaWitness.Std.Forms.LoadStore.Pair.LdpswPre
public import IsaWitness.Std.Forms.LoadStore.Pair.Stnp
public import IsaWitness.Std.Forms.LoadStore.Pair.StpOffset
public import IsaWitness.Std.Forms.LoadStore.Pair.StpPost
public import IsaWitness.Std.Forms.LoadStore.Pair.StpPre
public import IsaWitness.Std.Forms.LoadStore.Prefetch.PrfmImm
public import IsaWitness.Std.Forms.LoadStore.Prefetch.PrfmReg
public import IsaWitness.Std.Forms.LoadStore.Prefetch.Prfum
public import IsaWitness.Std.Forms.LoadStore.Prefetch.Rprfm
public import IsaWitness.Std.Forms.LoadStore.Reg.Ldr
public import IsaWitness.Std.Forms.LoadStore.Reg.Ldrb
public import IsaWitness.Std.Forms.LoadStore.Reg.Ldrh
public import IsaWitness.Std.Forms.LoadStore.Reg.Ldrsb
public import IsaWitness.Std.Forms.LoadStore.Reg.Ldrsh
public import IsaWitness.Std.Forms.LoadStore.Reg.Ldrsw
public import IsaWitness.Std.Forms.LoadStore.Reg.Str
public import IsaWitness.Std.Forms.LoadStore.Reg.Strb
public import IsaWitness.Std.Forms.LoadStore.Reg.Strh
public import IsaWitness.Std.Forms.LoadStore.Unpriv.Ldtr
public import IsaWitness.Std.Forms.LoadStore.Unpriv.Ldtrb
public import IsaWitness.Std.Forms.LoadStore.Unpriv.Ldtrh
public import IsaWitness.Std.Forms.LoadStore.Unpriv.Ldtrsb
public import IsaWitness.Std.Forms.LoadStore.Unpriv.Ldtrsh
public import IsaWitness.Std.Forms.LoadStore.Unpriv.Ldtrsw
public import IsaWitness.Std.Forms.LoadStore.Unpriv.Sttr
public import IsaWitness.Std.Forms.LoadStore.Unpriv.Sttrb
public import IsaWitness.Std.Forms.LoadStore.Unpriv.Sttrh
public import IsaWitness.Std.Forms.LoadStore.Unscaled.Ldur
public import IsaWitness.Std.Forms.LoadStore.Unscaled.Ldurb
public import IsaWitness.Std.Forms.LoadStore.Unscaled.Ldurh
public import IsaWitness.Std.Forms.LoadStore.Unscaled.Ldursb
public import IsaWitness.Std.Forms.LoadStore.Unscaled.Ldursh
public import IsaWitness.Std.Forms.LoadStore.Unscaled.Ldursw
public import IsaWitness.Std.Forms.LoadStore.Unscaled.Stur
public import IsaWitness.Std.Forms.LoadStore.Unscaled.Sturb
public import IsaWitness.Std.Forms.LoadStore.Unscaled.Sturh
public import IsaWitness.Std.Forms.LoadStore.Unsigned.Ldr
public import IsaWitness.Std.Forms.LoadStore.Unsigned.Ldrb
public import IsaWitness.Std.Forms.LoadStore.Unsigned.Ldrh
public import IsaWitness.Std.Forms.LoadStore.Unsigned.Ldrsb
public import IsaWitness.Std.Forms.LoadStore.Unsigned.Ldrsh
public import IsaWitness.Std.Forms.LoadStore.Unsigned.Ldrsw
public import IsaWitness.Std.Forms.LoadStore.Unsigned.Str
public import IsaWitness.Std.Forms.LoadStore.Unsigned.Strb
public import IsaWitness.Std.Forms.LoadStore.Unsigned.Strh
public import IsaWitness.Std.Forms.LogicalImm.Bundle
public import IsaWitness.Std.Forms.LogicalShift.Bundle
public import IsaWitness.Std.Forms.MoveWide.Bundle
public import IsaWitness.Std.Forms.MoveWide.Witness
public import IsaWitness.Std.Forms.Multiply.Bundle
public import IsaWitness.Std.Forms.MultiplySubLong.Bundle
public import IsaWitness.Std.Forms.Reversal.Bundle
public import IsaWitness.Std.Forms.ScalarFP.CompareForms
public import IsaWitness.Std.Forms.ScalarFP.ConvertForms
public import IsaWitness.Std.Forms.ScalarFP.Fmov
public import IsaWitness.Std.Forms.ScalarFP.FmovGenForm
public import IsaWitness.Std.Forms.ScalarFP.FromIntScaledForms
public import IsaWitness.Std.Forms.ScalarFP.JavaScriptToIntForm
public import IsaWitness.Std.Forms.ScalarFP.MinMaxForms
public import IsaWitness.Std.Forms.ScalarFP.MoveForms
public import IsaWitness.Std.Forms.ScalarFP.NegatedArithmeticForms
public import IsaWitness.Std.Forms.ScalarFP.PrecisionForm
public import IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegralForms
public import IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegralNForms
public import IsaWitness.Std.Forms.ScalarFP.SignForms
public import IsaWitness.Std.Forms.ScalarFP.SimdBulkToFixedForms.Fcvtms
public import IsaWitness.Std.Forms.ScalarFP.SimdBulkToFixedForms.Fcvtmu
public import IsaWitness.Std.Forms.ScalarFP.SimdBulkToFixedForms.Fcvtns
public import IsaWitness.Std.Forms.ScalarFP.SimdBulkToFixedForms.Fcvtnu
public import IsaWitness.Std.Forms.ScalarFP.SimdBulkToFixedForms.Fcvtps
public import IsaWitness.Std.Forms.ScalarFP.SimdBulkToFixedForms.Fcvtpu
public import IsaWitness.Std.Forms.ScalarFP.SimdBulkToFixedForms.Fcvtzs
public import IsaWitness.Std.Forms.ScalarFP.SimdBulkToFixedForms.Fcvtzu
public import IsaWitness.Std.Forms.ScalarFP.SimdNarrowFPForm
public import IsaWitness.Std.Forms.ScalarFP.SimdOddNarrowForms
public import IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegralForms
public import IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegralNForms
public import IsaWitness.Std.Forms.ScalarFP.SimdScaledFromFixedForms
public import IsaWitness.Std.Forms.ScalarFP.SimdScaledToFixedForms
public import IsaWitness.Std.Forms.ScalarFP.SimdToFixedForms
public import IsaWitness.Std.Forms.ScalarFP.SimdUnscaledFromFixedForms
public import IsaWitness.Std.Forms.ScalarFP.SimdWidenFPForm
public import IsaWitness.Std.Forms.ScalarFP.ToFixedForms
public import IsaWitness.Std.Forms.ScalarFP.ToIntForms
public import IsaWitness.Std.Forms.ScalarFP.ToIntScaledForms
public import IsaWitness.Std.Forms.ScalarFP.Witness
public import IsaWitness.Std.Forms.SimdFpImmediate.Witness
public import IsaWitness.Std.Forms.SimdFpLiteral
public import IsaWitness.Std.Forms.SimdFpOrdered
public import IsaWitness.Std.Forms.SimdFpPair.Witness
public import IsaWitness.Std.Forms.SimdFpRegister
public import IsaWitness.Std.Forms.SimdFpUnsigned.Witness
public import IsaWitness.Std.Forms.SimdStructure.MultiplePostDecode
public import IsaWitness.Std.Forms.SimdStructure.MultipleRestForms
public import IsaWitness.Std.Forms.SimdStructure.SingleStructureForms
public import IsaWitness.Std.Forms.SimdStructure.SingleStructureRest
public import IsaWitness.Std.Forms.SimdStructure.Witness
public import IsaWitness.Std.Forms.SubtractPointer.Bundle
public import IsaWitness.Std.Forms.Sve.Bundle
public import IsaWitness.Std.Forms.System.Bundle
public import IsaWitness.Std.Forms.System.Csdb
public import IsaWitness.Std.Forms.System.DebugChangeForms
public import IsaWitness.Std.Forms.System.DsbForms
public import IsaWitness.Std.Forms.System.El0CallForms
public import IsaWitness.Std.Forms.System.FeatureHints
public import IsaWitness.Std.Forms.System.FixedHints
public import IsaWitness.Std.Forms.System.Hint
public import IsaWitness.Std.Forms.System.Hlt
public import IsaWitness.Std.Forms.System.Immediate
public import IsaWitness.Std.Forms.System.ImmediateComplete
public import IsaWitness.Std.Forms.System.Isb
public import IsaWitness.Std.Forms.System.PacHint
public import IsaWitness.Std.Forms.System.PaciaHint
public import IsaWitness.Std.Forms.System.PacibHint
public import IsaWitness.Std.Forms.System.Registers
public import IsaWitness.Std.Forms.System.KeyedWitness
public import IsaWitness.Std.Forms.System.Sb
public import IsaWitness.Std.Forms.System.Sysl
public import IsaWitness.Std.Forms.System.Sysp
public import IsaWitness.Std.Forms.System.TimedWaitForms
public import IsaWitness.Std.Forms.System.Udf
public import IsaWitness.Std.Forms.System.XpacHint
public import IsaWitness.Std.Forms.VariableShift.Bundle
public import IsaWitness.Std.Forms.VectorArithmetic.AbsDiffForms
public import IsaWitness.Std.Forms.VectorArithmetic.AbsDiffLongForms
public import IsaWitness.Std.Forms.VectorArithmetic.Bundle
public import IsaWitness.Std.Forms.VectorArithmetic.CmgeZeroScalar
public import IsaWitness.Std.Forms.VectorArithmetic.Cmhs
public import IsaWitness.Std.Forms.VectorArithmetic.CompareExtended
public import IsaWitness.Std.Forms.VectorArithmetic.DotProductForms
public import IsaWitness.Std.Forms.VectorArithmetic.HighNarrowForms
public import IsaWitness.Std.Forms.VectorArithmetic.ImmediateRightShiftForms
public import IsaWitness.Std.Forms.VectorArithmetic.IndexedMultiplyAccumulateForms
public import IsaWitness.Std.Forms.VectorArithmetic.IndexedMultiplyForms
public import IsaWitness.Std.Forms.VectorArithmetic.IndexedMultiplyLongForms
public import IsaWitness.Std.Forms.VectorArithmetic.IntegerBinaryForms
public import IsaWitness.Std.Forms.VectorArithmetic.IntegerReciprocalForms
public import IsaWitness.Std.Forms.VectorArithmetic.MatrixMultiplyForms
public import IsaWitness.Std.Forms.VectorArithmetic.MixedDotProductForms
public import IsaWitness.Std.Forms.VectorArithmetic.MultiplyAccumulateForms
public import IsaWitness.Std.Forms.VectorArithmetic.MultiplyForms
public import IsaWitness.Std.Forms.VectorArithmetic.MultiplyLongAccumulateVectorForms
public import IsaWitness.Std.Forms.VectorArithmetic.MultiplyLongVectorForms
public import IsaWitness.Std.Forms.VectorArithmetic.Rshrn
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingArithmeticForms.MulHigh
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingArithmeticForms.MulHighAcc
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingArithmeticForms.SatAdd
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingArithmeticForms.SatMixedAdd
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingArithmeticForms.SatNegAbs
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingArithmeticForms.SatSub
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingArithmeticForms.VariableShiftSqrshl
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingArithmeticForms.VariableShiftSqshl
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingArithmeticForms.VariableShiftSrshl
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingArithmeticForms.VariableShiftSshl
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingArithmeticForms.VariableShiftUqrshl
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingArithmeticForms.VariableShiftUqshl
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingArithmeticForms.VariableShiftUrshl
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingArithmeticForms.VariableShiftUshl
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingImmediateForms
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingIndexedHighForms
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingLongForms
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingNarrowForms
public import IsaWitness.Std.Forms.VectorArithmetic.ShiftInsertForms
public import IsaWitness.Std.Forms.VectorArithmetic.Shll
public import IsaWitness.Std.Forms.VectorArithmetic.Shrn
public import IsaWitness.Std.Forms.VectorArithmetic.Smaxp
public import IsaWitness.Std.Forms.VectorArithmetic.Smaxv
public import IsaWitness.Std.Forms.VectorArithmetic.Sminp
public import IsaWitness.Std.Forms.VectorArithmetic.Sminv
public import IsaWitness.Std.Forms.VectorArithmetic.Sshll
public import IsaWitness.Std.Forms.VectorArithmetic.Umaxv
public import IsaWitness.Std.Forms.VectorArithmetic.Uminp
public import IsaWitness.Std.Forms.VectorArithmetic.Uminv
public import IsaWitness.Std.Forms.VectorArithmetic.UnsignedRightShiftForms
public import IsaWitness.Std.Forms.VectorArithmetic.Ushl
public import IsaWitness.Std.Forms.VectorArithmetic.WidenAddForms
public import IsaWitness.Std.Forms.VectorLogical.Bundle
public import IsaWitness.Std.Forms.VectorLogical.FmovImmediate
public import IsaWitness.Std.Forms.VectorPermute.Bundle
public import IsaWitness.Std.Forms.VectorTransfer.Bundle

/-! # The forms table (generated by gen_forms_table.py; do not edit)

`Forms.table f` is the proved `FormWitness` of every supported inventory form, and `none` for the
forms in `Forms.unsupported`. It is exposed data (decision 90): a `Form.casesOn` term in
constructor order, so `Forms.table .x` reduces to the form's witness by `rfl`. -/

namespace IsaWitness.Std.Forms
set_option maxRecDepth 100000

@[expose] public section

/-- Inventory forms without a witness. -/
def unsupported : List Form := [.«fsqrt_float_aarch64_instrs_float_arithmetic_unary»]

/-- The forms table: each supported form's proved witness, `none` for `unsupported`. -/
noncomputable def table : (f : Form) → Option (FormWitness f) := fun f =>
  Form.casesOn (motive := fun f => Option (FormWitness f)) f
    (some IsaWitness.Std.Forms.Cssc.Abs.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.AbsScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.AbsVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.NegScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.NegVector.witness)
    (some IsaWitness.Std.Forms.AddSubCarry.Adc.witness)
    (some IsaWitness.Std.Forms.AddSubCarry.Adcs.witness)
    (some IsaWitness.Std.Forms.AddSubCarry.Sbc.witness)
    (some IsaWitness.Std.Forms.AddSubCarry.Sbcs.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.AddScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.AddVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SubScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SubVector.witness)
    (some IsaWitness.Std.Forms.AddSubShift.Add.witness)
    (some IsaWitness.Std.Forms.AddSubShift.Adds.witness)
    (some IsaWitness.Std.Forms.AddSubShift.Sub.witness)
    (some IsaWitness.Std.Forms.AddSubShift.Subs.witness)
    (some IsaWitness.Std.Forms.AddSubImm.Add.witness)
    (some IsaWitness.Std.Forms.AddSubImm.Adds.witness)
    (some IsaWitness.Std.Forms.AddSubImm.Sub.witness)
    (some IsaWitness.Std.Forms.AddSubImm.Subs.witness)
    (some IsaWitness.Std.Forms.AddSubExtend.Add.witness)
    (some IsaWitness.Std.Forms.AddSubExtend.Adds.witness)
    (some IsaWitness.Std.Forms.AddSubExtend.Sub.witness)
    (some IsaWitness.Std.Forms.AddSubExtend.Subs.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Addhn.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Raddhn.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Rsubhn.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Subhn.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.AddpVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.AddpScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Addv.witness)
    (some IsaWitness.Std.Forms.AddressRelative.Adr.witness)
    (some IsaWitness.Std.Forms.AddressRelative.Adrp.witness)
    (some IsaWitness.Std.Forms.Crypto.AESD.witness)
    (some IsaWitness.Std.Forms.Crypto.AESE.witness)
    (some IsaWitness.Std.Forms.Crypto.AESIMC.witness)
    (some IsaWitness.Std.Forms.Crypto.AESMC.witness)
    (some IsaWitness.Std.Forms.LogicalImm.And.witness)
    (some IsaWitness.Std.Forms.LogicalImm.Ands.witness)
    (some IsaWitness.Std.Forms.LogicalImm.Eor.witness)
    (some IsaWitness.Std.Forms.LogicalImm.Orr.witness)
    (some IsaWitness.Std.Forms.VectorLogical.And.witness)
    (some IsaWitness.Std.Forms.VectorLogical.BicReg.witness)
    (some IsaWitness.Std.Forms.VectorLogical.Orn.witness)
    (some IsaWitness.Std.Forms.VectorLogical.OrrReg.witness)
    (some IsaWitness.Std.Forms.LogicalShift.And.witness)
    (some IsaWitness.Std.Forms.LogicalShift.Ands.witness)
    (some IsaWitness.Std.Forms.LogicalShift.Bic.witness)
    (some IsaWitness.Std.Forms.LogicalShift.Bics.witness)
    (some IsaWitness.Std.Forms.LogicalShift.Eon.witness)
    (some IsaWitness.Std.Forms.LogicalShift.Eor.witness)
    (some IsaWitness.Std.Forms.LogicalShift.Orn.witness)
    (some IsaWitness.Std.Forms.LogicalShift.Orr.witness)
    (some IsaWitness.Std.Forms.VariableShift.Asrv.witness)
    (some IsaWitness.Std.Forms.VariableShift.Lslv.witness)
    (some IsaWitness.Std.Forms.VariableShift.Lsrv.witness)
    (some IsaWitness.Std.Forms.VariableShift.Rorv.witness)
    (some IsaWitness.Std.Forms.IntegerPac.Autda.witness)
    (some IsaWitness.Std.Forms.IntegerPac.Autdb.witness)
    (some IsaWitness.Std.Forms.IntegerPac.Autia.witness)
    (some IsaWitness.Std.Forms.System.Autia.witness)
    (some IsaWitness.Std.Forms.IntegerPac.Autib.witness)
    (some IsaWitness.Std.Forms.System.Autib.witness)
    (some IsaWitness.Std.Forms.FlagManipulate.Axflag.witness)
    (some IsaWitness.Std.Forms.Branch.B.witness)
    (some IsaWitness.Std.Forms.Branch.BL.witness)
    (some IsaWitness.Std.Forms.Branch.BCond.witness)
    (some IsaWitness.Std.Forms.Branch.BCCond.witness)
    (some IsaWitness.Std.Forms.Crypto.BCAX.witness)
    (some IsaWitness.Std.Forms.Bitfield.Bfm.witness)
    (some IsaWitness.Std.Forms.Bitfield.Sbfm.witness)
    (some IsaWitness.Std.Forms.Bitfield.Ubfm.witness)
    (some IsaWitness.Std.Forms.VectorLogical.BicImm.witness)
    (some IsaWitness.Std.Forms.VectorLogical.Movi.witness)
    (some IsaWitness.Std.Forms.VectorLogical.Mvni.witness)
    (some IsaWitness.Std.Forms.VectorLogical.OrrImm.witness)
    (some IsaWitness.Std.Forms.VectorLogical.Bif.witness)
    (some IsaWitness.Std.Forms.VectorLogical.Bit.witness)
    (some IsaWitness.Std.Forms.VectorLogical.Bsl.witness)
    (some IsaWitness.Std.Forms.VectorLogical.Eor.witness)
    (some IsaWitness.Std.Forms.Branch.BLR.witness)
    (some IsaWitness.Std.Forms.Branch.BLRA.witness)
    (some IsaWitness.Std.Forms.Branch.BR.witness)
    (some IsaWitness.Std.Forms.Branch.BRA.witness)
    (some IsaWitness.Std.Forms.Branch.RET.witness)
    (some IsaWitness.Std.Forms.Branch.RETA.witness)
    (some IsaWitness.Std.Forms.System.Brk.witness)
    (some IsaWitness.Std.Forms.Branch.BTI.witness)
    (some IsaWitness.Std.Forms.System.Chkfeat.witness)
    (some IsaWitness.Std.Forms.System.Clrbhb.witness)
    (some IsaWitness.Std.Forms.System.Csdb.witness)
    (some IsaWitness.Std.Forms.System.Dgh.witness)
    (some IsaWitness.Std.Forms.System.Esb.witness)
    (some IsaWitness.Std.Forms.Branch.GCSB.witness)
    (some IsaWitness.Std.Forms.System.Hint.witness)
    (some IsaWitness.Std.Forms.System.Nop.witness)
    (some IsaWitness.Std.Forms.System.Psb.witness)
    (some IsaWitness.Std.Forms.System.Sev.witness)
    (some IsaWitness.Std.Forms.System.Sevl.witness)
    (some IsaWitness.Std.Forms.System.Tsb.witness)
    (some IsaWitness.Std.Forms.System.Wfe.witness)
    (some IsaWitness.Std.Forms.System.Wfi.witness)
    (some IsaWitness.Std.Forms.System.Yield.witness)
    (some IsaWitness.Std.Forms.LoadStore.Atomic.CAS.witness)
    (some IsaWitness.Std.Forms.LoadStore.Atomic.CASB.witness)
    (some IsaWitness.Std.Forms.LoadStore.Atomic.CASH.witness)
    (some IsaWitness.Std.Forms.Branch.CBNZ.witness)
    (some IsaWitness.Std.Forms.Branch.CBZ.witness)
    (some IsaWitness.Std.Forms.Conditional.CcmnReg.witness)
    (some IsaWitness.Std.Forms.Conditional.CcmpReg.witness)
    (some IsaWitness.Std.Forms.Conditional.CcmnImm.witness)
    (some IsaWitness.Std.Forms.Conditional.CcmpImm.witness)
    (some IsaWitness.Std.Forms.FlagManipulate.Cfinv.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Cls.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Clz.witness)
    (some IsaWitness.Std.Forms.LeadingCount.Cls.witness)
    (some IsaWitness.Std.Forms.LeadingCount.Clz.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.CmeqZeroScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.CmeqZero.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.CmgeZeroScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.CmgeZero.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.CmgtZeroScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.CmgtZero.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.CmleZeroScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.CmleZero.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.CmeqRegScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.CmeqReg.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.CmtstScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Cmtst.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.CmgeRegScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.CmgeReg.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.CmgtRegScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.CmgtReg.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.CmhiScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Cmhi.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.CmhsScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Cmhs.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.CmltZeroScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.CmltZero.witness)
    (some IsaWitness.Std.Forms.Cssc.Cnt.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Cnt.witness)
    (some IsaWitness.Std.Forms.Crc.Crc32.witness)
    (some IsaWitness.Std.Forms.Crc.Crc32c.witness)
    (some IsaWitness.Std.Forms.Conditional.Csel.witness)
    (some IsaWitness.Std.Forms.Conditional.Csinc.witness)
    (some IsaWitness.Std.Forms.Conditional.Csinv.witness)
    (some IsaWitness.Std.Forms.Conditional.Csneg.witness)
    (some IsaWitness.Std.Forms.Cssc.Ctz.witness)
    (some IsaWitness.Std.Forms.System.Dcps1.fullWitness)
    (some IsaWitness.Std.Forms.System.Dcps2.fullWitness)
    (some IsaWitness.Std.Forms.System.Dcps3.fullWitness)
    (some IsaWitness.Std.Forms.System.Dmb.witness)
    (some IsaWitness.Std.Forms.Branch.DRPS.witness)
    (some IsaWitness.Std.Forms.System.Dsb.witness)
    (some IsaWitness.Std.Forms.System.DsbNxs.witness)
    (some IsaWitness.Std.Forms.VectorTransfer.DupScalar.witness)
    (some IsaWitness.Std.Forms.VectorTransfer.DupVector.witness)
    (some IsaWitness.Std.Forms.VectorTransfer.DupGeneral.witness)
    (some IsaWitness.Std.Forms.Crypto.EOR3.witness)
    (some IsaWitness.Std.Forms.Branch.ERET.witness)
    (some IsaWitness.Std.Forms.Branch.ERETA.witness)
    (some IsaWitness.Std.Forms.VectorPermute.Ext.witness)
    (some IsaWitness.Std.Forms.Extract.Extr.witness)
    (some IsaWitness.Std.Forms.ScalarFP.Fabs.witness)
    (some IsaWitness.Std.Forms.ScalarFP.Fmov.witness)
    (some IsaWitness.Std.Forms.ScalarFP.Fneg.witness)
    (some IsaWitness.Std.Forms.ScalarFP.Fccmp.witness)
    (some IsaWitness.Std.Forms.ScalarFP.Fccmpe.witness)
    (some IsaWitness.Std.Forms.ScalarFP.Fcmp.witness)
    (some IsaWitness.Std.Forms.ScalarFP.Fcmpe.witness)
    (some IsaWitness.Std.Forms.ScalarFP.Fcsel.witness)
    (some IsaWitness.Std.Forms.ScalarFP.Fcvt.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtasHalfScalar.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtasFullScalar.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtasHalfVector.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtasFullVector.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtauHalfScalar.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtauFullScalar.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtauHalfVector.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtauFullVector.witness)
    (some IsaWitness.Std.Forms.ScalarFP.Fcvtas.witness)
    (some IsaWitness.Std.Forms.ScalarFP.Fcvtau.witness)
    (some IsaWitness.Std.Forms.ScalarFP.Fcvtms.witness)
    (some IsaWitness.Std.Forms.ScalarFP.Fcvtmu.witness)
    (some IsaWitness.Std.Forms.ScalarFP.Fcvtns.witness)
    (some IsaWitness.Std.Forms.ScalarFP.Fcvtnu.witness)
    (some IsaWitness.Std.Forms.ScalarFP.Fcvtps.witness)
    (some IsaWitness.Std.Forms.ScalarFP.Fcvtpu.witness)
    (some IsaWitness.Std.Forms.ScalarFP.Fcvtzs.witness)
    (some IsaWitness.Std.Forms.ScalarFP.Fcvtzu.witness)
    (some IsaWitness.Std.Forms.ScalarFP.Fjcvtzs.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FmovGen.witness)
    (some IsaWitness.Std.Forms.ScalarFP.Scvtf.witness)
    (some IsaWitness.Std.Forms.ScalarFP.Ucvtf.witness)
    (some IsaWitness.Std.Forms.ScalarFP.Fcvtl.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtmsHalfScalar.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtmsFullScalar.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtmsHalfVector.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtmsFullVector.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtmuHalfScalar.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtmuFullScalar.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtmuHalfVector.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtmuFullVector.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtnsHalfScalar.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtnsFullScalar.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtnsHalfVector.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtnsFullVector.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtnuHalfScalar.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtnuFullScalar.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtnuHalfVector.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtnuFullVector.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtpsHalfScalar.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtpsFullScalar.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtpsHalfVector.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtpsFullVector.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtpuHalfScalar.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtpuFullScalar.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtpuHalfVector.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtpuFullVector.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtzsHalfScalar.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtzsFullScalar.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtzsHalfVector.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtzsFullVector.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtzuHalfScalar.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtzuFullScalar.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtzuHalfVector.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtzuFullVector.witness)
    (some IsaWitness.Std.Forms.ScalarFP.Fcvtn.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtxnScalar.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FcvtxnVector.witness)
    (some IsaWitness.Std.Forms.ScalarFP.ToIntScaled.Fcvtzs.witness)
    (some IsaWitness.Std.Forms.ScalarFP.ToIntScaled.Fcvtzu.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FromIntScaled.Scvtf.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FromIntScaled.Ucvtf.witness)
    (some IsaWitness.Std.Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.witness)
    (some IsaWitness.Std.Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.witness)
    (some IsaWitness.Std.Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.witness)
    (some IsaWitness.Std.Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.witness)
    (some IsaWitness.Std.Forms.VectorLogical.FmovHalfImmediate.witness)
    (some IsaWitness.Std.Forms.VectorLogical.FmovImmediate.witness)
    (some IsaWitness.Std.Forms.ScalarFP.FmovImm.witness)
    (some IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegralN.Frint32x.witness)
    (some IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegralN.Frint32z.witness)
    (some IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegralN.Frint64x.witness)
    (some IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegralN.Frint64z.witness)
    (some IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.witness)
    (some IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.witness)
    (some IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.witness)
    (some IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.witness)
    (some IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.witness)
    (some IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegral.FrintAVector.witness)
    (some IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.witness)
    (some IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegral.FrintIVector.witness)
    (some IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.witness)
    (some IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegral.FrintMVector.witness)
    (some IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.witness)
    (some IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegral.FrintNVector.witness)
    (some IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.witness)
    (some IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegral.FrintPVector.witness)
    (some IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.witness)
    (some IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegral.FrintXVector.witness)
    (some IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.witness)
    (some IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegral.FrintZVector.witness)
    (some IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegral.FrintA.witness)
    (some IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegral.FrintI.witness)
    (some IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegral.FrintM.witness)
    (some IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegral.FrintN.witness)
    (some IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegral.FrintP.witness)
    (some IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegral.FrintX.witness)
    (some IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegral.FrintZ.witness)
    (some IsaWitness.Std.Forms.System.Hlt.witness)
    (some IsaWitness.Std.Forms.System.Hvc.witness)
    (some IsaWitness.Std.Forms.VectorTransfer.InsVector.witness)
    (some IsaWitness.Std.Forms.VectorTransfer.InsGeneral.witness)
    (some IsaWitness.Std.Forms.System.Isb.witness)
    (some IsaWitness.Std.Forms.SimdStructure.Ld1Lane.witness)
    (some IsaWitness.Std.Forms.SimdStructure.Ld1LanePost.witness)
    (some IsaWitness.Std.Forms.SimdStructure.Ld1Replicate.witness)
    (some IsaWitness.Std.Forms.SimdStructure.Ld1ReplicatePost.witness)
    (some IsaWitness.Std.Forms.SimdStructure.Ld2Lane.witness)
    (some IsaWitness.Std.Forms.SimdStructure.Ld2LanePost.witness)
    (some IsaWitness.Std.Forms.SimdStructure.Ld2Replicate.witness)
    (some IsaWitness.Std.Forms.SimdStructure.Ld2ReplicatePost.witness)
    (some IsaWitness.Std.Forms.SimdStructure.Ld3Lane.witness)
    (some IsaWitness.Std.Forms.SimdStructure.Ld3LanePost.witness)
    (some IsaWitness.Std.Forms.SimdStructure.Ld3Replicate.witness)
    (some IsaWitness.Std.Forms.SimdStructure.Ld3ReplicatePost.witness)
    (some IsaWitness.Std.Forms.SimdStructure.Ld4Lane.witness)
    (some IsaWitness.Std.Forms.SimdStructure.Ld4LanePost.witness)
    (some IsaWitness.Std.Forms.SimdStructure.Ld4Replicate.witness)
    (some IsaWitness.Std.Forms.SimdStructure.Ld4ReplicatePost.witness)
    (some IsaWitness.Std.Forms.SimdStructure.St1Lane.witness)
    (some IsaWitness.Std.Forms.SimdStructure.St1LanePost.witness)
    (some IsaWitness.Std.Forms.SimdStructure.St2Lane.witness)
    (some IsaWitness.Std.Forms.SimdStructure.St2LanePost.witness)
    (some IsaWitness.Std.Forms.SimdStructure.St3Lane.witness)
    (some IsaWitness.Std.Forms.SimdStructure.St3LanePost.witness)
    (some IsaWitness.Std.Forms.SimdStructure.St4Lane.witness)
    (some IsaWitness.Std.Forms.SimdStructure.St4LanePost.witness)
    (some IsaWitness.Std.Forms.SimdStructure.Ld1.witness)
    (some IsaWitness.Std.Forms.SimdStructure.Ld1MultiplePost.witness)
    (some IsaWitness.Std.Forms.SimdStructure.Ld2.witness)
    (some IsaWitness.Std.Forms.SimdStructure.Ld2MultiplePost.witness)
    (some IsaWitness.Std.Forms.SimdStructure.Ld3.witness)
    (some IsaWitness.Std.Forms.SimdStructure.Ld3MultiplePost.witness)
    (some IsaWitness.Std.Forms.SimdStructure.Ld4.witness)
    (some IsaWitness.Std.Forms.SimdStructure.Ld4MultiplePost.witness)
    (some IsaWitness.Std.Forms.SimdStructure.St1.witness)
    (some IsaWitness.Std.Forms.SimdStructure.St1MultiplePost.witness)
    (some IsaWitness.Std.Forms.SimdStructure.St2.witness)
    (some IsaWitness.Std.Forms.SimdStructure.St2MultiplePost.witness)
    (some IsaWitness.Std.Forms.SimdStructure.St3.witness)
    (some IsaWitness.Std.Forms.SimdStructure.St3MultiplePost.witness)
    (some IsaWitness.Std.Forms.SimdStructure.St4.witness)
    (some IsaWitness.Std.Forms.SimdStructure.St4MultiplePost.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ld64b.witness)
    (some IsaWitness.Std.Forms.LoadStore.Atomic.LDADD.witness)
    (some IsaWitness.Std.Forms.LoadStore.Atomic.LDADDB.witness)
    (some IsaWitness.Std.Forms.LoadStore.Atomic.LDADDH.witness)
    (some IsaWitness.Std.Forms.LoadStore.Atomic.LDCLR.witness)
    (some IsaWitness.Std.Forms.LoadStore.Atomic.LDCLRB.witness)
    (some IsaWitness.Std.Forms.LoadStore.Atomic.LDCLRH.witness)
    (some IsaWitness.Std.Forms.LoadStore.Atomic.LDEOR.witness)
    (some IsaWitness.Std.Forms.LoadStore.Atomic.LDEORB.witness)
    (some IsaWitness.Std.Forms.LoadStore.Atomic.LDEORH.witness)
    (some IsaWitness.Std.Forms.LoadStore.Atomic.LDSET.witness)
    (some IsaWitness.Std.Forms.LoadStore.Atomic.LDSETB.witness)
    (some IsaWitness.Std.Forms.LoadStore.Atomic.LDSETH.witness)
    (some IsaWitness.Std.Forms.LoadStore.Atomic.LDSMAX.witness)
    (some IsaWitness.Std.Forms.LoadStore.Atomic.LDSMAXB.witness)
    (some IsaWitness.Std.Forms.LoadStore.Atomic.LDSMAXH.witness)
    (some IsaWitness.Std.Forms.LoadStore.Atomic.LDSMIN.witness)
    (some IsaWitness.Std.Forms.LoadStore.Atomic.LDSMINB.witness)
    (some IsaWitness.Std.Forms.LoadStore.Atomic.LDSMINH.witness)
    (some IsaWitness.Std.Forms.LoadStore.Atomic.LDUMAX.witness)
    (some IsaWitness.Std.Forms.LoadStore.Atomic.LDUMAXB.witness)
    (some IsaWitness.Std.Forms.LoadStore.Atomic.LDUMAXH.witness)
    (some IsaWitness.Std.Forms.LoadStore.Atomic.LDUMIN.witness)
    (some IsaWitness.Std.Forms.LoadStore.Atomic.LDUMINB.witness)
    (some IsaWitness.Std.Forms.LoadStore.Atomic.LDUMINH.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ordered.LDAPR.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ordered.LDAPR_WB.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ordered.LDAPRB.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ordered.LDAPRH.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ordered.LDAPUR.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURB.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURH.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURSB.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURSH.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURSW.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ordered.STLUR.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ordered.STLURB.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ordered.STLURH.witness)
    (some IsaWitness.Std.Forms.SimdFpOrdered.Ldapur.witness)
    (some IsaWitness.Std.Forms.SimdFpOrdered.Stlur.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ordered.LDAR.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ordered.LDARB.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ordered.LDARH.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ordered.LDLAR.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ordered.LDLARB.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ordered.LDLARH.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ordered.STLLR.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ordered.STLLRB.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ordered.STLLRH.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ordered.STLR.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ordered.STLR_WB.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ordered.STLRB.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ordered.STLRH.witness)
    (some IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXP.witness)
    (some IsaWitness.Std.Forms.LoadStore.Exclusive.LDXP.witness)
    (some IsaWitness.Std.Forms.LoadStore.Exclusive.STLXP.witness)
    (some IsaWitness.Std.Forms.LoadStore.Exclusive.STXP.witness)
    (some IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXR.witness)
    (some IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXRB.witness)
    (some IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXRH.witness)
    (some IsaWitness.Std.Forms.LoadStore.Exclusive.LDXR.witness)
    (some IsaWitness.Std.Forms.LoadStore.Exclusive.LDXRB.witness)
    (some IsaWitness.Std.Forms.LoadStore.Exclusive.LDXRH.witness)
    (some IsaWitness.Std.Forms.LoadStore.Exclusive.STLXR.witness)
    (some IsaWitness.Std.Forms.LoadStore.Exclusive.STLXRB.witness)
    (some IsaWitness.Std.Forms.LoadStore.Exclusive.STLXRH.witness)
    (some IsaWitness.Std.Forms.LoadStore.Exclusive.STXR.witness)
    (some IsaWitness.Std.Forms.LoadStore.Exclusive.STXRB.witness)
    (some IsaWitness.Std.Forms.LoadStore.Exclusive.STXRH.witness)
    (some IsaWitness.Std.Forms.LoadStore.Atomic.LDCLRP.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ldnp.witness)
    (some IsaWitness.Std.Forms.LoadStore.Stnp.witness)
    (some IsaWitness.Std.Forms.SimdFpPair.Ldnp.witness)
    (some IsaWitness.Std.Forms.SimdFpPair.Stnp.witness)
    (some IsaWitness.Std.Forms.SimdFpPair.LdpPost.witness)
    (some IsaWitness.Std.Forms.SimdFpPair.LdpPre.witness)
    (some IsaWitness.Std.Forms.SimdFpPair.LdpOffset.witness)
    (some IsaWitness.Std.Forms.SimdFpPair.StpPost.witness)
    (some IsaWitness.Std.Forms.SimdFpPair.StpPre.witness)
    (some IsaWitness.Std.Forms.SimdFpPair.StpOffset.witness)
    (some IsaWitness.Std.Forms.LoadStore.LdpPost.witness)
    (some IsaWitness.Std.Forms.LoadStore.LdpPre.witness)
    (some IsaWitness.Std.Forms.LoadStore.LdpOffset.witness)
    (some IsaWitness.Std.Forms.LoadStore.LdpswPost.witness)
    (some IsaWitness.Std.Forms.LoadStore.LdpswPre.witness)
    (some IsaWitness.Std.Forms.LoadStore.LdpswOffset.witness)
    (some IsaWitness.Std.Forms.LoadStore.StpPost.witness)
    (some IsaWitness.Std.Forms.LoadStore.StpPre.witness)
    (some IsaWitness.Std.Forms.LoadStore.StpOffset.witness)
    (some IsaWitness.Std.Forms.SimdFpImmediate.LdrPost.witness)
    (some IsaWitness.Std.Forms.SimdFpImmediate.LdrPre.witness)
    (some IsaWitness.Std.Forms.SimdFpUnsigned.Ldr.witness)
    (some IsaWitness.Std.Forms.SimdFpImmediate.StrPost.witness)
    (some IsaWitness.Std.Forms.SimdFpImmediate.StrPre.witness)
    (some IsaWitness.Std.Forms.SimdFpUnsigned.Str.witness)
    (some IsaWitness.Std.Forms.LoadStore.LdrLit.witness)
    (some IsaWitness.Std.Forms.LoadStore.LdrswLit.witness)
    (some IsaWitness.Std.Forms.LoadStore.PrfmLit.witness)
    (some IsaWitness.Std.Forms.SimdFpLiteral.witness)
    (some IsaWitness.Std.Forms.LoadStore.LdrImmPost.witness)
    (some IsaWitness.Std.Forms.LoadStore.LdrImmPre.witness)
    (some IsaWitness.Std.Forms.LoadStore.LdrImmU.witness)
    (some IsaWitness.Std.Forms.LoadStore.LdrbImmPost.witness)
    (some IsaWitness.Std.Forms.LoadStore.LdrbImmPre.witness)
    (some IsaWitness.Std.Forms.LoadStore.LdrbImmU.witness)
    (some IsaWitness.Std.Forms.LoadStore.LdrhImmPost.witness)
    (some IsaWitness.Std.Forms.LoadStore.LdrhImmPre.witness)
    (some IsaWitness.Std.Forms.LoadStore.LdrhImmU.witness)
    (some IsaWitness.Std.Forms.LoadStore.LdrsbImmPost.witness)
    (some IsaWitness.Std.Forms.LoadStore.LdrsbImmPre.witness)
    (some IsaWitness.Std.Forms.LoadStore.LdrsbImmU.witness)
    (some IsaWitness.Std.Forms.LoadStore.LdrshImmPost.witness)
    (some IsaWitness.Std.Forms.LoadStore.LdrshImmPre.witness)
    (some IsaWitness.Std.Forms.LoadStore.LdrshImmU.witness)
    (some IsaWitness.Std.Forms.LoadStore.LdrswImmPost.witness)
    (some IsaWitness.Std.Forms.LoadStore.LdrswImmPre.witness)
    (some IsaWitness.Std.Forms.LoadStore.LdrswImmU.witness)
    (some IsaWitness.Std.Forms.LoadStore.StrImmPost.witness)
    (some IsaWitness.Std.Forms.LoadStore.StrImmPre.witness)
    (some IsaWitness.Std.Forms.LoadStore.StrImmU.witness)
    (some IsaWitness.Std.Forms.LoadStore.StrbImmPost.witness)
    (some IsaWitness.Std.Forms.LoadStore.StrbImmPre.witness)
    (some IsaWitness.Std.Forms.LoadStore.StrbImmU.witness)
    (some IsaWitness.Std.Forms.LoadStore.StrhImmPost.witness)
    (some IsaWitness.Std.Forms.LoadStore.StrhImmPre.witness)
    (some IsaWitness.Std.Forms.LoadStore.StrhImmU.witness)
    (some IsaWitness.Std.Forms.LoadStore.LdrReg.witness)
    (some IsaWitness.Std.Forms.LoadStore.LdrbReg.witness)
    (some IsaWitness.Std.Forms.LoadStore.LdrhReg.witness)
    (some IsaWitness.Std.Forms.LoadStore.LdrsbReg.witness)
    (some IsaWitness.Std.Forms.LoadStore.LdrshReg.witness)
    (some IsaWitness.Std.Forms.LoadStore.LdrswReg.witness)
    (some IsaWitness.Std.Forms.LoadStore.PrfmReg.witness)
    (some IsaWitness.Std.Forms.LoadStore.StrReg.witness)
    (some IsaWitness.Std.Forms.LoadStore.StrbReg.witness)
    (some IsaWitness.Std.Forms.LoadStore.StrhReg.witness)
    (some IsaWitness.Std.Forms.SimdFpRegister.Ldr.witness)
    (some IsaWitness.Std.Forms.SimdFpRegister.Str.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ldra.witness)
    (some IsaWitness.Std.Forms.LoadStore.Atomic.LDSETP.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ldtr.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ldtrb.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ldtrh.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ldtrsb.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ldtrsh.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ldtrsw.witness)
    (some IsaWitness.Std.Forms.LoadStore.Sttr.witness)
    (some IsaWitness.Std.Forms.LoadStore.Sttrb.witness)
    (some IsaWitness.Std.Forms.LoadStore.Sttrh.witness)
    (some IsaWitness.Std.Forms.SimdFpImmediate.Ldur.witness)
    (some IsaWitness.Std.Forms.SimdFpImmediate.Stur.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ldur.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ldurb.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ldurh.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ldursb.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ldursh.witness)
    (some IsaWitness.Std.Forms.LoadStore.Ldursw.witness)
    (some IsaWitness.Std.Forms.LoadStore.Prfum.witness)
    (some IsaWitness.Std.Forms.LoadStore.Stur.witness)
    (some IsaWitness.Std.Forms.LoadStore.Sturb.witness)
    (some IsaWitness.Std.Forms.LoadStore.Sturh.witness)
    (some IsaWitness.Std.Forms.Multiply.Madd.witness)
    (some IsaWitness.Std.Forms.Multiply.Msub.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.MlaVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.MlsVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.MlaElement.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.MlsElement.witness)
    (some IsaWitness.Std.Forms.MoveWide.Movk.witness)
    (some IsaWitness.Std.Forms.MoveWide.Movn.witness)
    (some IsaWitness.Std.Forms.MoveWide.Movz.witness)
    (some IsaWitness.Std.Forms.System.Mrs.keyedWitness)
    (some IsaWitness.Std.Forms.System.Msr.keyedWitness)
    (some IsaWitness.Std.Forms.System.MsrImmediate.fullWitness)
    (some IsaWitness.Std.Forms.VectorArithmetic.MulVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.PmulVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.MulElement.witness)
    (some IsaWitness.Std.Forms.VectorLogical.Not.witness)
    (some IsaWitness.Std.Forms.IntegerPac.Pacda.witness)
    (some IsaWitness.Std.Forms.IntegerPac.Pacdb.witness)
    (some IsaWitness.Std.Forms.IntegerPac.Pacga.witness)
    (some IsaWitness.Std.Forms.IntegerPac.Pacia.witness)
    (some IsaWitness.Std.Forms.System.PaciaHint.witness)
    (some IsaWitness.Std.Forms.IntegerPac.Pacib.witness)
    (some IsaWitness.Std.Forms.System.PacibHint.witness)
    (some IsaWitness.Std.Forms.Crypto.PMULL.witness)
    (some IsaWitness.Std.Forms.LoadStore.PrfmImm.witness)
    (some IsaWitness.Std.Forms.Crypto.RAX1.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Rbit.witness)
    (some IsaWitness.Std.Forms.Reversal.Rbit.witness)
    (some IsaWitness.Std.Forms.Reversal.Rev.witness)
    (some IsaWitness.Std.Forms.Reversal.Rev16.witness)
    (some IsaWitness.Std.Forms.Reversal.Rev32.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Rev16.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Rev32.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Rev64.witness)
    (some IsaWitness.Std.Forms.FlagManipulate.Rmif.witness)
    (some IsaWitness.Std.Forms.LoadStore.Rprfm.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Rshrn.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Shrn.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SabaVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SabdVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UabaVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UabdVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SabalVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SabdlVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UabalVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UabdlVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Sadalp.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Saddlp.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Uadalp.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Uaddlp.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Saddl.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Ssubl.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Uaddl.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Usubl.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Saddlv.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Uaddlv.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Saddw.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Ssubw.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Uaddw.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Usubw.witness)
    (some IsaWitness.Std.Forms.System.Sb.witness)
    (some IsaWitness.Std.Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.witness)
    (some IsaWitness.Std.Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.witness)
    (some IsaWitness.Std.Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.witness)
    (some IsaWitness.Std.Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.witness)
    (some IsaWitness.Std.Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.witness)
    (some IsaWitness.Std.Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.witness)
    (some IsaWitness.Std.Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.witness)
    (some IsaWitness.Std.Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.witness)
    (some IsaWitness.Std.Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.witness)
    (some IsaWitness.Std.Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.witness)
    (some IsaWitness.Std.Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.witness)
    (some IsaWitness.Std.Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.witness)
    (some IsaWitness.Std.Forms.Divide.Sdiv.witness)
    (some IsaWitness.Std.Forms.Divide.Udiv.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SdotVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UdotVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SdotElement.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UdotElement.witness)
    (some IsaWitness.Std.Forms.FlagManipulate.Setf.witness)
    (some IsaWitness.Std.Forms.Crypto.SHA1C.witness)
    (some IsaWitness.Std.Forms.Crypto.SHA1H.witness)
    (some IsaWitness.Std.Forms.Crypto.SHA1M.witness)
    (some IsaWitness.Std.Forms.Crypto.SHA1P.witness)
    (some IsaWitness.Std.Forms.Crypto.SHA1SU0.witness)
    (some IsaWitness.Std.Forms.Crypto.SHA1SU1.witness)
    (some IsaWitness.Std.Forms.Crypto.SHA256H.witness)
    (some IsaWitness.Std.Forms.Crypto.SHA256H2.witness)
    (some IsaWitness.Std.Forms.Crypto.SHA256SU0.witness)
    (some IsaWitness.Std.Forms.Crypto.SHA256SU1.witness)
    (some IsaWitness.Std.Forms.Crypto.SHA512H.witness)
    (some IsaWitness.Std.Forms.Crypto.SHA512H2.witness)
    (some IsaWitness.Std.Forms.Crypto.SHA512SU0.witness)
    (some IsaWitness.Std.Forms.Crypto.SHA512SU1.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.ShaddVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UhaddVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.ShlScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.ShlVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Shll.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.ShsubVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UhsubVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SliScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SliVector.witness)
    (some IsaWitness.Std.Forms.Crypto.SM3PARTW1.witness)
    (some IsaWitness.Std.Forms.Crypto.SM3PARTW2.witness)
    (some IsaWitness.Std.Forms.Crypto.SM3SS1.witness)
    (some IsaWitness.Std.Forms.Crypto.SM3TT1A.witness)
    (some IsaWitness.Std.Forms.Crypto.SM3TT1B.witness)
    (some IsaWitness.Std.Forms.Crypto.SM3TT2A.witness)
    (some IsaWitness.Std.Forms.Crypto.SM3TT2B.witness)
    (some IsaWitness.Std.Forms.Crypto.SM4E.witness)
    (some IsaWitness.Std.Forms.Crypto.SM4EKEY.witness)
    (some IsaWitness.Std.Forms.Multiply.Smaddl.witness)
    (some IsaWitness.Std.Forms.MultiplySubLong.Smsubl.witness)
    (some IsaWitness.Std.Forms.Multiply.Umaddl.witness)
    (some IsaWitness.Std.Forms.MultiplySubLong.Umsubl.witness)
    (some IsaWitness.Std.Forms.Cssc.Smax.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SmaxVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SminVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UmaxVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UminVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Smaxp.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Sminp.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Umaxp.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Uminp.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Smaxv.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Sminv.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Umaxv.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Uminv.witness)
    (some IsaWitness.Std.Forms.System.Smc.witness)
    (some IsaWitness.Std.Forms.Cssc.Smin.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SmlalVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SmlslVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UmlalVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UmlslVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SmlalElement.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SmlslElement.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UmlalElement.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UmlslElement.witness)
    (some IsaWitness.Std.Forms.VectorTransfer.Smov.witness)
    (some IsaWitness.Std.Forms.Multiply.Smulh.witness)
    (some IsaWitness.Std.Forms.Multiply.Umulh.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SmullVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UmullVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SmullElement.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UmullElement.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqabsScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqabsVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqnegScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqnegVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqaddScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqaddVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UqaddScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UqaddVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqdmlalIndexedScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqdmlalIndexedVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqdmlslIndexedScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqdmlslIndexedVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqdmlalScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqdmlalVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqdmlslScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqdmlslVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqdmulhScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqdmulhVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqrdmulhScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqrdmulhVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqdmulhElementScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqdmulhElementVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqrdmulhElementScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqrdmulhElementVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqdmullScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqdmullVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqdmullIndexedScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqdmullIndexedVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqrdmlahScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqrdmlahVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqrdmlshScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqrdmlshVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqrdmlahElementScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqrdmlahElementVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqrdmlshElementScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqrdmlshElementVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqrshlScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqrshlVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqshlScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqshlVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SrshlScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SrshlVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SshlScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SshlVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UqrshlScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UqrshlVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UqshlScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UqshlVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UrshlScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UrshlVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UshlScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Ushl.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqrshrnScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqrshrnVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqshrnScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqshrnVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UqrshrnScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UqrshrnVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UqshrnScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UqshrnVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqrshrunScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqrshrunVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqshrunScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqshrunVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqshlImmediateScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqshlImmediateVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqshluImmediateScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqshluImmediateVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UqshlImmediateScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UqshlImmediateVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqsubScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqsubVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UqsubScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UqsubVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqxtnScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqxtnVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UqxtnScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UqxtnVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqxtunScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SqxtunVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SrhaddVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UrhaddVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SriScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SriVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SrshrScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SrshrVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SrsraScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SrsraVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SshrScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SshrVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SsraScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SsraVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UrshrScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UrshrVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UrsraScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UrsraVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UshrScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UshrVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UsraScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UsraVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Sshll.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Ushll.witness)
    (some IsaWitness.Std.Forms.LoadStore.St64b.witness)
    (some IsaWitness.Std.Forms.LoadStore.St64bv.witness)
    (some IsaWitness.Std.Forms.LoadStore.St64bv0.witness)
    (some IsaWitness.Std.Forms.SubtractPointer.Subp.witness)
    (some IsaWitness.Std.Forms.SubtractPointer.Subps.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SudotElement.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UsdotElement.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SuqaddScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.SuqaddVector.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UsqaddScalar.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UsqaddVector.witness)
    (some IsaWitness.Std.Forms.System.Svc.witness)
    (some IsaWitness.Std.Forms.LoadStore.Atomic.SWP.witness)
    (some IsaWitness.Std.Forms.LoadStore.Atomic.SWPB.witness)
    (some IsaWitness.Std.Forms.LoadStore.Atomic.SWPH.witness)
    (some IsaWitness.Std.Forms.LoadStore.Atomic.SWPP.witness)
    (some IsaWitness.Std.Forms.System.Sys.fullWitness)
    (some IsaWitness.Std.Forms.System.Sysl.fullWitness)
    (some IsaWitness.Std.Forms.System.Sysp.fullWitness)
    (some IsaWitness.Std.Forms.VectorTransfer.Tbl.witness)
    (some IsaWitness.Std.Forms.VectorTransfer.Tbx.witness)
    (some IsaWitness.Std.Forms.Branch.TBNZ.witness)
    (some IsaWitness.Std.Forms.Branch.TBZ.witness)
    (some IsaWitness.Std.Forms.VectorPermute.Trn1.witness)
    (some IsaWitness.Std.Forms.VectorPermute.Trn2.witness)
    (some IsaWitness.Std.Forms.System.Udf.witness)
    (some IsaWitness.Std.Forms.Cssc.Umax.witness)
    (some IsaWitness.Std.Forms.Cssc.Umin.witness)
    (some IsaWitness.Std.Forms.VectorTransfer.Umov.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Urecpe.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Ursqrte.witness)
    (some IsaWitness.Std.Forms.VectorPermute.Uzp1.witness)
    (some IsaWitness.Std.Forms.VectorPermute.Uzp2.witness)
    (some IsaWitness.Std.Forms.System.Wfet.fullWitness)
    (some IsaWitness.Std.Forms.System.Wfit.fullWitness)
    (some IsaWitness.Std.Forms.FlagManipulate.Xaflag.witness)
    (some IsaWitness.Std.Forms.Crypto.XAR.witness)
    (some IsaWitness.Std.Forms.IntegerPac.Xpac.witness)
    (some IsaWitness.Std.Forms.System.XpacHint.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Xtn.witness)
    (some IsaWitness.Std.Forms.VectorPermute.Zip1.witness)
    (some IsaWitness.Std.Forms.VectorPermute.Zip2.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Smmla.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Ummla.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.Usmmla.witness)
    (some IsaWitness.Std.Forms.VectorArithmetic.UsdotVector.witness)
    (some IsaWitness.Std.Forms.Sve.Cntd.witness)
    (some IsaWitness.Std.Forms.ScalarFP.Fadd.witness)
    (some IsaWitness.Std.Forms.ScalarFP.Fdiv.witness)
    (some IsaWitness.Std.Forms.ScalarFP.Fmadd.witness)
    (some IsaWitness.Std.Forms.ScalarFP.MinMax.Fmax.witness)
    (some IsaWitness.Std.Forms.ScalarFP.MinMax.Fmaxnm.witness)
    (some IsaWitness.Std.Forms.ScalarFP.MinMax.Fmin.witness)
    (some IsaWitness.Std.Forms.ScalarFP.MinMax.Fminnm.witness)
    (some IsaWitness.Std.Forms.ScalarFP.NegatedArithmetic.Fmsub.witness)
    (some IsaWitness.Std.Forms.ScalarFP.Fmul.witness)
    (some IsaWitness.Std.Forms.ScalarFP.NegatedArithmetic.Fnmadd.witness)
    (some IsaWitness.Std.Forms.ScalarFP.NegatedArithmetic.Fnmsub.witness)
    (some IsaWitness.Std.Forms.ScalarFP.NegatedArithmetic.Fnmul.witness)
    (none)
    (some IsaWitness.Std.Forms.ScalarFP.Fsub.witness)

end

public section

/-- Every form outside `unsupported` has a witness. -/
theorem table_total : ∀ f, f ∉ unsupported → (table f).isSome := by
  intro f hf
  cases f <;> first
    | rfl
    | exact absurd (by simp [unsupported]) hf

end

end IsaWitness.Std.Forms
