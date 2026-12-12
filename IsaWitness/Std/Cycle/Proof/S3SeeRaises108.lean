module
public import IsaWitness.Std.Forms.System.KeyedWitness
public import IsaWitness.Std.Cycle.Proof.S3SeeRaisesMore
public import IsaWitness.Std.Cycle.Proof.S3SeeClean
import all IsaWitness.Std.Cycle.Proof.S3SeeRaisesMore
import all IsaWitness.Std.Forms.System.Immediate
import all IsaWitness.Std.Forms.System.Registers
import all IsaWitness.Std.Forms.System.TimedWaitForms
import all IsaWitness.Std.Forms.System.ImmediateComplete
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

/-! S3 (c): every witness program raises only `allowedKinds` (generated by genraises3.py). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Std.Cycle.Proof.S3SeeRaises
set_option maxHeartbeats 4000000

public section

theorem s_AddSubCarry_Sbc : ∀ c ∈ (IsaWitness.Std.Forms.AddSubCarry.Sbc.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.AddSubCarry.Sbc.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_AddSubCarry_Sbcs : ∀ c ∈ (IsaWitness.Std.Forms.AddSubCarry.Sbcs.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.AddSubCarry.Sbcs.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_Bitfield_Bfm : ∀ c ∈ (IsaWitness.Std.Forms.Bitfield.Bfm.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.Bitfield.Bfm.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_Bitfield_Sbfm : ∀ c ∈ (IsaWitness.Std.Forms.Bitfield.Sbfm.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.Bitfield.Sbfm.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_Crypto_SM3SS1 : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.SM3SS1.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.Crypto.SM3SS1.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_Crypto_SM3TT1A : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.SM3TT1A.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.Crypto.SM3TT1A.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_Crypto_SM3TT1B : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.SM3TT1B.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.Crypto.SM3TT1B.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_Crypto_SM3TT2A : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.SM3TT2A.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.Crypto.SM3TT2A.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_Divide_Sdiv : ∀ c ∈ (IsaWitness.Std.Forms.Divide.Sdiv.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.Divide.Sdiv.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_Divide_Udiv : ∀ c ∈ (IsaWitness.Std.Forms.Divide.Udiv.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.Divide.Udiv.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_LoadStore_LdrhImmU : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrhImmU.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.LoadStore.LdrhImmU.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done) | (ssimd_rk_cases; done)

theorem s_LoadStore_Ordered_LDARH : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDARH.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.LoadStore.Ordered.LDARH.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_LoadStore_Ordered_LDLAR : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDLAR.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.LoadStore.Ordered.LDLAR.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_LoadStore_Ordered_LDLARB : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDLARB.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.LoadStore.Ordered.LDLARB.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_LoadStore_Ordered_LDLARH : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDLARH.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.LoadStore.Ordered.LDLARH.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_LogicalImm_And : ∀ c ∈ (IsaWitness.Std.Forms.LogicalImm.And.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.LogicalImm.And.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_LogicalImm_Ands : ∀ c ∈ (IsaWitness.Std.Forms.LogicalImm.Ands.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.LogicalImm.Ands.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_LogicalImm_Eor : ∀ c ∈ (IsaWitness.Std.Forms.LogicalImm.Eor.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.LogicalImm.Eor.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_Multiply_Smulh : ∀ c ∈ (IsaWitness.Std.Forms.Multiply.Smulh.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.Multiply.Smulh.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_System_Mrs_full : ∀ c ∈ (IsaWitness.Std.Forms.System.Mrs.fullWitness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.System.Mrs.fullWitness).effects.raises_ok rfl c hc real x) | (srk_cases; done) | (ssimd_rk_cases; done)

-- D238 (1): the same row for the keyed witness the table now uses.
theorem s_System_Mrs_keyed : ∀ c ∈ (IsaWitness.Std.Forms.System.Mrs.keyedWitness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.System.Mrs.keyedWitness).effects.raises_ok rfl c hc real x) | (srk_cases; done) | (ssimd_rk_cases; done)

theorem s_System_Msr_full : ∀ c ∈ (IsaWitness.Std.Forms.System.Msr.fullWitness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.System.Msr.fullWitness).effects.raises_ok rfl c hc real x) | (srk_cases; done) | (ssimd_rk_cases; done)

-- D238 (1): the same row for the keyed witness the table now uses.
theorem s_System_Msr_keyed : ∀ c ∈ (IsaWitness.Std.Forms.System.Msr.keyedWitness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.System.Msr.keyedWitness).effects.raises_ok rfl c hc real x) | (srk_cases; done) | (ssimd_rk_cases; done)

theorem s_System_Sysl_full : ∀ c ∈ (IsaWitness.Std.Forms.System.Sysl.fullWitness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.System.Sysl.fullWitness).effects.raises_ok rfl c hc real x) | (srk_cases; done) | (ssimd_rk_cases; done)

theorem s_System_Sysp_full : ∀ c ∈ (IsaWitness.Std.Forms.System.Sysp.fullWitness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.System.Sysp.fullWitness).effects.raises_ok rfl c hc real x) | (srk_cases; done) | (ssimd_rk_cases; done)

theorem s_System_Wfi : ∀ c ∈ (IsaWitness.Std.Forms.System.Wfi.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.System.Wfi.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_System_Yield : ∀ c ∈ (IsaWitness.Std.Forms.System.Yield.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.System.Yield.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_VectorArithmetic_AddScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.AddScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorArithmetic.AddScalar.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_VectorArithmetic_Cmhi : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Cmhi.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorArithmetic.Cmhi.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_VectorArithmetic_Cmhs : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Cmhs.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorArithmetic.Cmhs.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_VectorArithmetic_CmhsScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.CmhsScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorArithmetic.CmhsScalar.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_VectorArithmetic_MulVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.MulVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorArithmetic.MulVector.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_VectorArithmetic_SabalVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SabalVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorArithmetic.SabalVector.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_VectorArithmetic_SabdlVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SabdlVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorArithmetic.SabdlVector.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_VectorArithmetic_SdotVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SdotVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorArithmetic.SdotVector.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done) | (ssimd_rk_cases; done)

theorem s_VectorArithmetic_SrsraVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SrsraVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorArithmetic.SrsraVector.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_VectorArithmetic_SshrScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SshrScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorArithmetic.SshrScalar.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_VectorArithmetic_SshrVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SshrVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorArithmetic.SshrVector.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_VectorArithmetic_SsraScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SsraScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorArithmetic.SsraScalar.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_VectorArithmetic_UabalVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UabalVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorArithmetic.UabalVector.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_VectorArithmetic_UabdVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UabdVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorArithmetic.UabdVector.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_VectorArithmetic_UdotVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UdotVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorArithmetic.UdotVector.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done) | (ssimd_rk_cases; done)

theorem s_VectorArithmetic_UmlalElement : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UmlalElement.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorArithmetic.UmlalElement.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_VectorLogical_And : ∀ c ∈ (IsaWitness.Std.Forms.VectorLogical.And.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorLogical.And.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_VectorTransfer_Smov : ∀ c ∈ (IsaWitness.Std.Forms.VectorTransfer.Smov.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorTransfer.Smov.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_VectorTransfer_Tbl : ∀ c ∈ (IsaWitness.Std.Forms.VectorTransfer.Tbl.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorTransfer.Tbl.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_VectorTransfer_Tbx : ∀ c ∈ (IsaWitness.Std.Forms.VectorTransfer.Tbx.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorTransfer.Tbx.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

end
end IsaWitness.Std.Cycle.Proof.S3SeeRaises
