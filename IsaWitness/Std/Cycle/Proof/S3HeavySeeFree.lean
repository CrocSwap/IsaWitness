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

open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Std.Cycle.Proof.S3HeavySeeFree
set_option autoImplicit false

/-!
# Named residual (decision 144): the heavy forms raise only SEE-free kinds

For each form below, every case program raises only `seeFreeKinds` (Undefined, ExceptionTaken, Unpredictable). The
census tactic is too slow on these forms: each re-walks thousands of FP-library (or pair-load) steps. Discharge is
pending shared per-library summary lemmas (decision 144). The census takes the `allowedKinds` version by `raises_mono`.
-/

public section

/-- **Residual (decision 144):** heavy FP-kernel / pair-load forms raise only `seeFreeKinds`. -/
structure HeavyFormsSeeFree : Prop where
  s_LoadStore_LdpOffset : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdpOffset.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_LoadStore_LdpPost : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdpPost.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_LoadStore_LdpPre : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdpPre.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_LoadStore_LdpswOffset : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdpswOffset.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_LoadStore_LdpswPost : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdpswPost.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_LoadStore_LdpswPre : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdpswPre.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_LoadStore_StpOffset : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.StpOffset.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_LoadStore_StpPost : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.StpPost.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_LoadStore_StpPre : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.StpPre.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_Fadd : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Fadd.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_FcvtasFullScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtasFullScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_FcvtasFullVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtasFullVector.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_FcvtauFullScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtauFullScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_FcvtauFullVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtauFullVector.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_FcvtmsFullScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtmsFullScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_FcvtmsFullVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtmsFullVector.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_FcvtmuFullScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtmuFullScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_FcvtmuFullVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtmuFullVector.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_FcvtnsFullScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtnsFullScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_FcvtnsFullVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtnsFullVector.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_FcvtnuFullScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtnuFullScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_FcvtnuFullVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtnuFullVector.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_FcvtpsFullScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtpsFullScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_FcvtpsFullVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtpsFullVector.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_FcvtpuFullScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtpuFullScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_FcvtpuFullVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtpuFullVector.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_FcvtxnScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtxnScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_FcvtxnVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtxnVector.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_FcvtzsFullScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtzsFullScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_FcvtzsFullVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtzsFullVector.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_FcvtzuFullScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtzuFullScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_FcvtzuFullVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtzuFullVector.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_Fdiv : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Fdiv.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_Fmadd : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Fmadd.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_FmovGen : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FmovGen.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_Fmul : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Fmul.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_FromIntScaled_Scvtf : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FromIntScaled.Scvtf.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_FromIntScaled_Ucvtf : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FromIntScaled.Ucvtf.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_Fsub : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Fsub.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_MinMax_Fmax : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.MinMax.Fmax.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_MinMax_Fmaxnm : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.MinMax.Fmaxnm.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_MinMax_Fmin : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.MinMax.Fmin.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_MinMax_Fminnm : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.MinMax.Fminnm.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_NegatedArithmetic_Fmsub : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.NegatedArithmetic.Fmsub.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_NegatedArithmetic_Fnmadd : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.NegatedArithmetic.Fnmadd.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_NegatedArithmetic_Fnmsub : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.NegatedArithmetic.Fnmsub.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_NegatedArithmetic_Fnmul : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.NegatedArithmetic.Fnmul.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_ScalarRoundIntegral_FrintA : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegral.FrintA.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_ScalarRoundIntegral_FrintI : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegral.FrintI.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_ScalarRoundIntegral_FrintM : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegral.FrintM.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_ScalarRoundIntegral_FrintN : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegral.FrintN.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_ScalarRoundIntegral_FrintP : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegral.FrintP.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_ScalarRoundIntegral_FrintX : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegral.FrintX.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_ScalarRoundIntegral_FrintZ : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegral.FrintZ.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_ScalarRoundIntegralN_Frint32x : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_ScalarRoundIntegralN_Frint32z : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_ScalarRoundIntegralN_Frint64x : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_ScalarRoundIntegralN_Frint64z : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_Scvtf : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Scvtf.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_SimdScaledFromFixed_ScvtfScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_SimdScaledFromFixed_ScvtfVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_SimdScaledFromFixed_UcvtfScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_SimdScaledFromFixed_UcvtfVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_SimdScaledToFixed_FcvtzsScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_SimdScaledToFixed_FcvtzsVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_SimdScaledToFixed_FcvtzuScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_SimdScaledToFixed_FcvtzuVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_SimdUnscaledFromFixed_ScvtfScalarFloat : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_SimdUnscaledFromFixed_ScvtfScalarHalf : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_SimdUnscaledFromFixed_ScvtfVectorFloat : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_SimdUnscaledFromFixed_ScvtfVectorHalf : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_SimdUnscaledFromFixed_UcvtfScalarFloat : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_SimdUnscaledFromFixed_UcvtfScalarHalf : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_SimdUnscaledFromFixed_UcvtfVectorFloat : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_SimdUnscaledFromFixed_UcvtfVectorHalf : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_ToIntScaled_Fcvtzs : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.ToIntScaled.Fcvtzs.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_ToIntScaled_Fcvtzu : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.ToIntScaled.Fcvtzu.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_ScalarFP_Ucvtf : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Ucvtf.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_SimdStructure_Ld4Lane : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.Ld4Lane.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds
  s_Sve_Cntd : ∀ c ∈ (IsaWitness.Std.Forms.Sve.Cntd.witness).spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] x,
      (c.prog real x).Raises seeFreeKinds

/-- The census's view: the same forms raise only `allowedKinds`. -/
theorem allowed_of_seeFree {p : Prog} (h : p.Raises seeFreeKinds) : p.Raises allowedKinds :=
  S3SeeRaisesSimd.raises_mono (by intro k hk; rw [seeFreeKinds_eq] at hk; rw [allowedKinds_eq]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; rcases hk with rfl | rfl | rfl <;> simp) h

end
end IsaWitness.Std.Cycle.Proof.S3HeavySeeFree
