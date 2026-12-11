module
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

theorem s_Branch_DRPS : ∀ c ∈ (IsaWitness.Std.Forms.Branch.DRPS.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.Branch.DRPS.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done) | (ssimd_rk_cases; done)

theorem s_Crypto_SHA512SU0 : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.SHA512SU0.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.Crypto.SHA512SU0.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_Crypto_SHA512SU1 : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.SHA512SU1.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.Crypto.SHA512SU1.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_Crypto_XAR : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.XAR.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.Crypto.XAR.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_FlagManipulate_Xaflag : ∀ c ∈ (IsaWitness.Std.Forms.FlagManipulate.Xaflag.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.FlagManipulate.Xaflag.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_IntegerPac_Autda : ∀ c ∈ (IsaWitness.Std.Forms.IntegerPac.Autda.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.IntegerPac.Autda.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done) | (ssimd_rk_cases; done)

theorem s_IntegerPac_Autdb : ∀ c ∈ (IsaWitness.Std.Forms.IntegerPac.Autdb.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.IntegerPac.Autdb.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done) | (ssimd_rk_cases; done)

theorem s_IntegerPac_Xpac : ∀ c ∈ (IsaWitness.Std.Forms.IntegerPac.Xpac.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.IntegerPac.Xpac.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done) | (ssimd_rk_cases; done)

theorem s_LoadStore_Exclusive_LDXRB : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Exclusive.LDXRB.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.LoadStore.Exclusive.LDXRB.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_LoadStore_Exclusive_LDXRH : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Exclusive.LDXRH.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.LoadStore.Exclusive.LDXRH.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_LoadStore_LdrLit : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrLit.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.LoadStore.LdrLit.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done) | (ssimd_rk_cases; done)

theorem s_LoadStore_Ordered_LDAPUR : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDAPUR.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.LoadStore.Ordered.LDAPUR.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_LoadStore_Ordered_LDAPURB : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURB.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURB.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_LoadStore_Ordered_LDAPURH : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURH.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURH.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_LoadStore_Prfum : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Prfum.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.LoadStore.Prfum.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done) | (ssimd_rk_cases; done)

theorem s_LoadStore_StrhImmU : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.StrhImmU.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.LoadStore.StrhImmU.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done) | (ssimd_rk_cases; done)

theorem s_Reversal_Rbit : ∀ c ∈ (IsaWitness.Std.Forms.Reversal.Rbit.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.Reversal.Rbit.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_Reversal_Rev : ∀ c ∈ (IsaWitness.Std.Forms.Reversal.Rev.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.Reversal.Rev.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_Reversal_Rev16 : ∀ c ∈ (IsaWitness.Std.Forms.Reversal.Rev16.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.Reversal.Rev16.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_Reversal_Rev32 : ∀ c ∈ (IsaWitness.Std.Forms.Reversal.Rev32.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.Reversal.Rev32.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_SubtractPointer_Subp : ∀ c ∈ (IsaWitness.Std.Forms.SubtractPointer.Subp.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.SubtractPointer.Subp.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_SubtractPointer_Subps : ∀ c ∈ (IsaWitness.Std.Forms.SubtractPointer.Subps.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.SubtractPointer.Subps.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_System_Chkfeat : ∀ c ∈ (IsaWitness.Std.Forms.System.Chkfeat.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.System.Chkfeat.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_System_Clrbhb : ∀ c ∈ (IsaWitness.Std.Forms.System.Clrbhb.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.System.Clrbhb.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_System_Csdb : ∀ c ∈ (IsaWitness.Std.Forms.System.Csdb.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.System.Csdb.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_System_Dsb : ∀ c ∈ (IsaWitness.Std.Forms.System.Dsb.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.System.Dsb.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_System_DsbNxs : ∀ c ∈ (IsaWitness.Std.Forms.System.DsbNxs.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.System.DsbNxs.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_System_Sb : ∀ c ∈ (IsaWitness.Std.Forms.System.Sb.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.System.Sb.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_System_XpacHint : ∀ c ∈ (IsaWitness.Std.Forms.System.XpacHint.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.System.XpacHint.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done) | (ssimd_rk_cases; done)

theorem s_VariableShift_Rorv : ∀ c ∈ (IsaWitness.Std.Forms.VariableShift.Rorv.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VariableShift.Rorv.witness).effects.raises_ok rfl c hc real x) | (srk_cases; done)

theorem s_VectorArithmetic_CmgeZero : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.CmgeZero.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorArithmetic.CmgeZero.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_VectorArithmetic_CmgtZero : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.CmgtZero.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorArithmetic.CmgtZero.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_VectorArithmetic_CmgtZeroScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.CmgtZeroScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorArithmetic.CmgtZeroScalar.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_VectorArithmetic_Raddhn : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Raddhn.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorArithmetic.Raddhn.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_VectorArithmetic_Rsubhn : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Rsubhn.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorArithmetic.Rsubhn.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_VectorArithmetic_ShaddVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.ShaddVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorArithmetic.ShaddVector.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_VectorArithmetic_Smaxv : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Smaxv.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorArithmetic.Smaxv.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_VectorArithmetic_Sminv : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Sminv.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorArithmetic.Sminv.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_VectorArithmetic_Subhn : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Subhn.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorArithmetic.Subhn.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_VectorArithmetic_SudotElement : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SudotElement.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorArithmetic.SudotElement.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_VectorArithmetic_Umaxp : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Umaxp.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorArithmetic.Umaxp.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_VectorArithmetic_Uminp : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Uminp.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorArithmetic.Uminp.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_VectorArithmetic_UqrshlScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UqrshlScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorArithmetic.UqrshlScalar.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_VectorArithmetic_UsdotElement : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UsdotElement.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorArithmetic.UsdotElement.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

theorem s_VectorArithmetic_Usubw : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Usubw.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Raises seeFreeKinds := by
  first | exact fun c hc real _ x => S3SeeRaisesSimd.raises_of_noRaise ((IsaWitness.Std.Forms.VectorArithmetic.Usubw.witness).effects.raises_ok rfl c hc real x) | (ssimd_rk_cases; done)

end
end IsaWitness.Std.Cycle.Proof.S3SeeRaises
