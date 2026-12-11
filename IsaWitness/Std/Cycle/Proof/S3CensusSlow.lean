module
public import IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
import all IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Forms.System.Immediate
import all IsaWitness.Std.Forms.System.Registers
import all IsaWitness.Std.Forms.System.TimedWaitForms
import all IsaWitness.Std.Forms.System.ImmediateComplete
import all IsaWitness.Std.Forms.System.Sysl
import all IsaWitness.Std.Forms.System.Sysp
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
public import IsaWitness.Std.Cycle.Proof.S3CensusFp
public import IsaWitness.Std.Cycle.Proof.S3BranchSets
public import IsaWitness.Std.Kit.UserView.EffectsAuto
import all IsaWitness.Std.Cycle.Proof.S3CensusFp
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Outcome
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.Arch.Exception.Internal.EntryFps
import all IsaWitness.Std.Arch.Exception.Internal.SveRestore
public import IsaWitness.Std.Cycle.Proof.S3ViewTSAuto
public import IsaWitness.Std.Cycle.Proof.S3ViewSve
public import IsaWitness.Std.Cycle.Proof.S3DrawsAuto
import all IsaWitness.Std.Cycle.Proof.S3DrawsAuto
public import IsaWitness.Std.Cycle.Proof.S3TakenQ

/-! # `CensusSlow` (decision 153): per-form census obligations whose ct-1 proof does not
build under the 200 s cap. One field per obligation, the exact statement of the theorem it stands for
(`S3Calls.c_X`, `S3Draws.d_X`, `S3Fp.fp_X`, `S3Vts.t_X`). Fallback set: discharged fields come out. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof IsaWitness.Std.Cycle.Proof.S3CallArgsAuto IsaWitness.Std.Cycle.Proof.S3CensusFpCore IsaWitness.Std.Cycle.Proof.S3ViewTS IsaWitness.Std.Cycle.Proof.S3DrawsAuto

namespace IsaWitness.Std.Cycle.Proof.S3CensusSlow
set_option maxHeartbeats 4000000

public section

/-- The census obligations left open at the land cutoff (decision 153). -/
structure CensusSlow : Prop where
  d_Branch_TBZ : ∀ c ∈ (IsaWitness.Std.Forms.Branch.TBZ.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).DrawsSafe
  d_LoadStore_Atomic_SWPH : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.SWPH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).DrawsSafe
  d_ScalarFP_NegatedArithmetic_Fmsub : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.NegatedArithmetic.Fmsub.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).DrawsSafe
  d_Sve_Cntd : ∀ c ∈ (IsaWitness.Std.Forms.Sve.Cntd.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).DrawsSafe
  d_System_XpacHint : ∀ c ∈ (IsaWitness.Std.Forms.System.XpacHint.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).DrawsSafe
  d_VectorArithmetic_SqrshrunScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqrshrunScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).DrawsSafe
  d_VectorArithmetic_SrshrScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SrshrScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).DrawsSafe
  d_VectorArithmetic_Sshll : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Sshll.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).DrawsSafe
  d_VectorArithmetic_UqshlImmediateScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UqshlImmediateScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).DrawsSafe
  d_VectorArithmetic_UqxtnScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UqxtnScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).DrawsSafe
  d_VectorArithmetic_UrshrScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UrshrScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).DrawsSafe
  d_VectorArithmetic_Ursqrte : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Ursqrte.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).DrawsSafe
  d_VectorArithmetic_UsdotElement : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UsdotElement.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).DrawsSafe
  t_Branch_TBNZ : ∀ c ∈ (IsaWitness.Std.Forms.Branch.TBNZ.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_Branch_TBZ : ∀ c ∈ (IsaWitness.Std.Forms.Branch.TBZ.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_Cssc_Umax : ∀ c ∈ (IsaWitness.Std.Forms.Cssc.Umax.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_IntegerPac_Xpac : ∀ c ∈ (IsaWitness.Std.Forms.IntegerPac.Xpac.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_LoadStore_Atomic_SWPB : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.SWPB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_LoadStore_Atomic_SWPH : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.SWPH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_LoadStore_St64bv : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.St64bv.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_LoadStore_St64bv0 : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.St64bv0.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_ScalarFP_Fmadd : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Fmadd.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_ScalarFP_MinMax_Fmax : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.MinMax.Fmax.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_ScalarFP_MinMax_Fminnm : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.MinMax.Fminnm.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_ScalarFP_NegatedArithmetic_Fmsub : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.NegatedArithmetic.Fmsub.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_ScalarFP_NegatedArithmetic_Fnmsub : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.NegatedArithmetic.Fnmsub.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_ScalarFP_NegatedArithmetic_Fnmul : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.NegatedArithmetic.Fnmul.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_System_Sysl_full : ∀ c ∈ (IsaWitness.Std.Forms.System.Sysl.fullWitness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_System_Sysp_full : ∀ c ∈ (IsaWitness.Std.Forms.System.Sysp.fullWitness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_System_Udf : ∀ c ∈ (IsaWitness.Std.Forms.System.Udf.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_System_Wfet_full : ∀ c ∈ (IsaWitness.Std.Forms.System.Wfet.fullWitness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_System_Wfit_full : ∀ c ∈ (IsaWitness.Std.Forms.System.Wfit.fullWitness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_System_XpacHint : ∀ c ∈ (IsaWitness.Std.Forms.System.XpacHint.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_VectorArithmetic_Smmla : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Smmla.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_VectorArithmetic_SqxtunVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqxtunVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_VectorArithmetic_SrhaddVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SrhaddVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_VectorArithmetic_SriVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SriVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_VectorArithmetic_SrshrScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SrshrScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_VectorArithmetic_SrsraVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SrsraVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_VectorArithmetic_Sshll : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Sshll.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_VectorArithmetic_SshrScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SshrScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_VectorArithmetic_SsraVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SsraVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_VectorArithmetic_SudotElement : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SudotElement.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_VectorArithmetic_Urecpe : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Urecpe.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_VectorArithmetic_UrshrScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UrshrScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_VectorArithmetic_Ursqrte : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Ursqrte.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_VectorArithmetic_UrsraVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UrsraVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_VectorArithmetic_UsdotElement : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UsdotElement.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_VectorArithmetic_UsdotVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UsdotVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_VectorArithmetic_UshrScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UshrScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_VectorArithmetic_UsqaddScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UsqaddScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_VectorArithmetic_UsqaddVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UsqaddVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_VectorArithmetic_UsraVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UsraVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  t_VectorPermute_Zip2 : ∀ c ∈ (IsaWitness.Std.Forms.VectorPermute.Zip2.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm
  q_AddSubCarry_Adc : ∀ c ∈ (IsaWitness.Std.Forms.AddSubCarry.Adc.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_AddSubCarry_Adcs : ∀ c ∈ (IsaWitness.Std.Forms.AddSubCarry.Adcs.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_AddSubCarry_Sbc : ∀ c ∈ (IsaWitness.Std.Forms.AddSubCarry.Sbc.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_AddSubCarry_Sbcs : ∀ c ∈ (IsaWitness.Std.Forms.AddSubCarry.Sbcs.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_AddSubExtend_Add : ∀ c ∈ (IsaWitness.Std.Forms.AddSubExtend.Add.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_AddSubExtend_Adds : ∀ c ∈ (IsaWitness.Std.Forms.AddSubExtend.Adds.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_AddSubExtend_Sub : ∀ c ∈ (IsaWitness.Std.Forms.AddSubExtend.Sub.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_AddSubExtend_Subs : ∀ c ∈ (IsaWitness.Std.Forms.AddSubExtend.Subs.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_AddSubImm_Add : ∀ c ∈ (IsaWitness.Std.Forms.AddSubImm.Add.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_AddSubImm_Adds : ∀ c ∈ (IsaWitness.Std.Forms.AddSubImm.Adds.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_AddSubImm_Sub : ∀ c ∈ (IsaWitness.Std.Forms.AddSubImm.Sub.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_AddSubImm_Subs : ∀ c ∈ (IsaWitness.Std.Forms.AddSubImm.Subs.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_AddSubShift_Add : ∀ c ∈ (IsaWitness.Std.Forms.AddSubShift.Add.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_AddSubShift_Adds : ∀ c ∈ (IsaWitness.Std.Forms.AddSubShift.Adds.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_AddSubShift_Sub : ∀ c ∈ (IsaWitness.Std.Forms.AddSubShift.Sub.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_AddSubShift_Subs : ∀ c ∈ (IsaWitness.Std.Forms.AddSubShift.Subs.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_AddressRelative_Adr : ∀ c ∈ (IsaWitness.Std.Forms.AddressRelative.Adr.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_AddressRelative_Adrp : ∀ c ∈ (IsaWitness.Std.Forms.AddressRelative.Adrp.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Bitfield_Bfm : ∀ c ∈ (IsaWitness.Std.Forms.Bitfield.Bfm.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Bitfield_Sbfm : ∀ c ∈ (IsaWitness.Std.Forms.Bitfield.Sbfm.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Bitfield_Ubfm : ∀ c ∈ (IsaWitness.Std.Forms.Bitfield.Ubfm.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Branch_B : ∀ c ∈ (IsaWitness.Std.Forms.Branch.B.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Branch_BCCond : ∀ c ∈ (IsaWitness.Std.Forms.Branch.BCCond.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Branch_BCond : ∀ c ∈ (IsaWitness.Std.Forms.Branch.BCond.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Branch_BL : ∀ c ∈ (IsaWitness.Std.Forms.Branch.BL.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Branch_BLR : ∀ c ∈ (IsaWitness.Std.Forms.Branch.BLR.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Branch_BLRA : ∀ c ∈ (IsaWitness.Std.Forms.Branch.BLRA.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Branch_BR : ∀ c ∈ (IsaWitness.Std.Forms.Branch.BR.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Branch_BRA : ∀ c ∈ (IsaWitness.Std.Forms.Branch.BRA.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Branch_BTI : ∀ c ∈ (IsaWitness.Std.Forms.Branch.BTI.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Branch_CBNZ : ∀ c ∈ (IsaWitness.Std.Forms.Branch.CBNZ.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Branch_CBZ : ∀ c ∈ (IsaWitness.Std.Forms.Branch.CBZ.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Branch_DRPS : ∀ c ∈ (IsaWitness.Std.Forms.Branch.DRPS.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Branch_ERET : ∀ c ∈ (IsaWitness.Std.Forms.Branch.ERET.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Branch_ERETA : ∀ c ∈ (IsaWitness.Std.Forms.Branch.ERETA.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Branch_GCSB : ∀ c ∈ (IsaWitness.Std.Forms.Branch.GCSB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Branch_RET : ∀ c ∈ (IsaWitness.Std.Forms.Branch.RET.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Branch_RETA : ∀ c ∈ (IsaWitness.Std.Forms.Branch.RETA.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Branch_TBNZ : ∀ c ∈ (IsaWitness.Std.Forms.Branch.TBNZ.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Branch_TBZ : ∀ c ∈ (IsaWitness.Std.Forms.Branch.TBZ.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Conditional_CcmnImm : ∀ c ∈ (IsaWitness.Std.Forms.Conditional.CcmnImm.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Conditional_CcmnReg : ∀ c ∈ (IsaWitness.Std.Forms.Conditional.CcmnReg.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Conditional_CcmpImm : ∀ c ∈ (IsaWitness.Std.Forms.Conditional.CcmpImm.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Conditional_CcmpReg : ∀ c ∈ (IsaWitness.Std.Forms.Conditional.CcmpReg.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Conditional_Csel : ∀ c ∈ (IsaWitness.Std.Forms.Conditional.Csel.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Conditional_Csinc : ∀ c ∈ (IsaWitness.Std.Forms.Conditional.Csinc.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Conditional_Csinv : ∀ c ∈ (IsaWitness.Std.Forms.Conditional.Csinv.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Conditional_Csneg : ∀ c ∈ (IsaWitness.Std.Forms.Conditional.Csneg.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Crc_Crc32 : ∀ c ∈ (IsaWitness.Std.Forms.Crc.Crc32.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Crc_Crc32c : ∀ c ∈ (IsaWitness.Std.Forms.Crc.Crc32c.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Crypto_AESD : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.AESD.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Crypto_AESE : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.AESE.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Crypto_AESIMC : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.AESIMC.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Crypto_AESMC : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.AESMC.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Crypto_BCAX : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.BCAX.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Crypto_EOR3 : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.EOR3.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Crypto_PMULL : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.PMULL.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Crypto_RAX1 : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.RAX1.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Crypto_SHA1C : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.SHA1C.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Crypto_SHA1H : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.SHA1H.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Crypto_SHA1M : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.SHA1M.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Crypto_SHA1P : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.SHA1P.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Crypto_SHA1SU0 : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.SHA1SU0.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Crypto_SHA1SU1 : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.SHA1SU1.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Crypto_SHA256H : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.SHA256H.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Crypto_SHA256H2 : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.SHA256H2.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Crypto_SHA256SU0 : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.SHA256SU0.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Crypto_SHA256SU1 : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.SHA256SU1.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Crypto_SHA512H : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.SHA512H.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Crypto_SHA512H2 : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.SHA512H2.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Crypto_SHA512SU0 : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.SHA512SU0.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Crypto_SHA512SU1 : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.SHA512SU1.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Crypto_SM3PARTW1 : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.SM3PARTW1.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Crypto_SM3PARTW2 : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.SM3PARTW2.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Crypto_SM3SS1 : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.SM3SS1.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Crypto_SM3TT1A : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.SM3TT1A.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Crypto_SM3TT1B : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.SM3TT1B.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Crypto_SM3TT2A : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.SM3TT2A.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Crypto_SM3TT2B : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.SM3TT2B.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Crypto_SM4E : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.SM4E.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Crypto_SM4EKEY : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.SM4EKEY.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Crypto_XAR : ∀ c ∈ (IsaWitness.Std.Forms.Crypto.XAR.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Cssc_Abs : ∀ c ∈ (IsaWitness.Std.Forms.Cssc.Abs.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Cssc_Cnt : ∀ c ∈ (IsaWitness.Std.Forms.Cssc.Cnt.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Cssc_Ctz : ∀ c ∈ (IsaWitness.Std.Forms.Cssc.Ctz.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Cssc_Smax : ∀ c ∈ (IsaWitness.Std.Forms.Cssc.Smax.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Cssc_Smin : ∀ c ∈ (IsaWitness.Std.Forms.Cssc.Smin.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Cssc_Umax : ∀ c ∈ (IsaWitness.Std.Forms.Cssc.Umax.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Cssc_Umin : ∀ c ∈ (IsaWitness.Std.Forms.Cssc.Umin.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Divide_Sdiv : ∀ c ∈ (IsaWitness.Std.Forms.Divide.Sdiv.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Divide_Udiv : ∀ c ∈ (IsaWitness.Std.Forms.Divide.Udiv.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Extract_Extr : ∀ c ∈ (IsaWitness.Std.Forms.Extract.Extr.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_FlagManipulate_Axflag : ∀ c ∈ (IsaWitness.Std.Forms.FlagManipulate.Axflag.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_FlagManipulate_Cfinv : ∀ c ∈ (IsaWitness.Std.Forms.FlagManipulate.Cfinv.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_FlagManipulate_Rmif : ∀ c ∈ (IsaWitness.Std.Forms.FlagManipulate.Rmif.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_FlagManipulate_Setf : ∀ c ∈ (IsaWitness.Std.Forms.FlagManipulate.Setf.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_FlagManipulate_Xaflag : ∀ c ∈ (IsaWitness.Std.Forms.FlagManipulate.Xaflag.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_IntegerPac_Autda : ∀ c ∈ (IsaWitness.Std.Forms.IntegerPac.Autda.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_IntegerPac_Autdb : ∀ c ∈ (IsaWitness.Std.Forms.IntegerPac.Autdb.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_IntegerPac_Autia : ∀ c ∈ (IsaWitness.Std.Forms.IntegerPac.Autia.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_IntegerPac_Autib : ∀ c ∈ (IsaWitness.Std.Forms.IntegerPac.Autib.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_IntegerPac_Pacda : ∀ c ∈ (IsaWitness.Std.Forms.IntegerPac.Pacda.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_IntegerPac_Pacdb : ∀ c ∈ (IsaWitness.Std.Forms.IntegerPac.Pacdb.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_IntegerPac_Pacga : ∀ c ∈ (IsaWitness.Std.Forms.IntegerPac.Pacga.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_IntegerPac_Pacia : ∀ c ∈ (IsaWitness.Std.Forms.IntegerPac.Pacia.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_IntegerPac_Pacib : ∀ c ∈ (IsaWitness.Std.Forms.IntegerPac.Pacib.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LeadingCount_Cls : ∀ c ∈ (IsaWitness.Std.Forms.LeadingCount.Cls.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LeadingCount_Clz : ∀ c ∈ (IsaWitness.Std.Forms.LeadingCount.Clz.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Atomic_CAS : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.CAS.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Atomic_CASB : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.CASB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Atomic_CASH : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.CASH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Atomic_LDADD : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDADD.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Atomic_LDADDB : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDADDB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Atomic_LDADDH : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDADDH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Atomic_LDCLR : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDCLR.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Atomic_LDCLRB : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDCLRB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Atomic_LDCLRH : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDCLRH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Atomic_LDCLRP : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDCLRP.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Atomic_LDEOR : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDEOR.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Atomic_LDEORB : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDEORB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Atomic_LDEORH : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDEORH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Atomic_LDSET : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDSET.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Atomic_LDSETB : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDSETB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Atomic_LDSETH : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDSETH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Atomic_LDSETP : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDSETP.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Atomic_LDSMAX : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDSMAX.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Atomic_LDSMAXB : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDSMAXB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Atomic_LDSMAXH : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDSMAXH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Atomic_LDSMIN : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDSMIN.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Atomic_LDSMINB : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDSMINB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Atomic_LDSMINH : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDSMINH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Atomic_LDUMAX : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDUMAX.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Atomic_LDUMAXB : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDUMAXB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Atomic_LDUMAXH : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDUMAXH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Atomic_LDUMIN : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDUMIN.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Atomic_LDUMINB : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDUMINB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Atomic_LDUMINH : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDUMINH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Atomic_SWP : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.SWP.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Atomic_SWPB : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.SWPB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Atomic_SWPH : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.SWPH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Atomic_SWPP : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.SWPP.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Exclusive_LDAXP : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXP.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Exclusive_LDAXR : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXR.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Exclusive_LDAXRB : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXRB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Exclusive_LDAXRH : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXRH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Exclusive_LDXP : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Exclusive.LDXP.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Exclusive_LDXR : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Exclusive.LDXR.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Exclusive_LDXRB : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Exclusive.LDXRB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Exclusive_LDXRH : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Exclusive.LDXRH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Exclusive_STLXP : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Exclusive.STLXP.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Exclusive_STLXR : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Exclusive.STLXR.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Exclusive_STLXRB : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Exclusive.STLXRB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Exclusive_STLXRH : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Exclusive.STLXRH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Exclusive_STXP : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Exclusive.STXP.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Exclusive_STXR : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Exclusive.STXR.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Exclusive_STXRB : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Exclusive.STXRB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Exclusive_STXRH : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Exclusive.STXRH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ld64b : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ld64b.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ldnp : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ldnp.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_LdpOffset : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdpOffset.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_LdpPost : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdpPost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_LdpPre : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdpPre.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_LdpswOffset : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdpswOffset.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_LdpswPost : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdpswPost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_LdpswPre : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdpswPre.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_LdrImmPost : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrImmPost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_LdrImmPre : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrImmPre.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_LdrImmU : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrImmU.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_LdrLit : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrLit.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_LdrReg : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrReg.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ldra : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ldra.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_LdrbImmPost : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrbImmPost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_LdrbImmPre : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrbImmPre.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_LdrbImmU : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrbImmU.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_LdrbReg : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrbReg.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_LdrhImmPost : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrhImmPost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_LdrhImmPre : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrhImmPre.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_LdrhImmU : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrhImmU.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_LdrhReg : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrhReg.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_LdrsbImmPost : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrsbImmPost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_LdrsbImmPre : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrsbImmPre.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_LdrsbImmU : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrsbImmU.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_LdrsbReg : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrsbReg.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_LdrshImmPost : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrshImmPost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_LdrshImmPre : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrshImmPre.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_LdrshImmU : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrshImmU.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_LdrshReg : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrshReg.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_LdrswImmPost : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrswImmPost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_LdrswImmPre : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrswImmPre.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_LdrswImmU : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrswImmU.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_LdrswLit : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrswLit.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_LdrswReg : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrswReg.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ldtr : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ldtr.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ldtrb : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ldtrb.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ldtrh : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ldtrh.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ldtrsb : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ldtrsb.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ldtrsh : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ldtrsh.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ldtrsw : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ldtrsw.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ldur : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ldur.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ldurb : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ldurb.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ldurh : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ldurh.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ldursb : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ldursb.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ldursh : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ldursh.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ldursw : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ldursw.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ordered_LDAPR : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDAPR.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ordered_LDAPRB : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDAPRB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ordered_LDAPRH : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDAPRH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ordered_LDAPR_WB : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDAPR_WB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ordered_LDAPUR : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDAPUR.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ordered_LDAPURB : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ordered_LDAPURH : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ordered_LDAPURSB : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURSB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ordered_LDAPURSH : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURSH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ordered_LDAPURSW : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURSW.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ordered_LDAR : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDAR.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ordered_LDARB : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDARB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ordered_LDARH : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDARH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ordered_LDLAR : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDLAR.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ordered_LDLARB : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDLARB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ordered_LDLARH : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDLARH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ordered_STLLR : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.STLLR.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ordered_STLLRB : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.STLLRB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ordered_STLLRH : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.STLLRH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ordered_STLR : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.STLR.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ordered_STLRB : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.STLRB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ordered_STLRH : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.STLRH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ordered_STLR_WB : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.STLR_WB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ordered_STLUR : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.STLUR.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ordered_STLURB : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.STLURB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Ordered_STLURH : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.STLURH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_PrfmImm : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.PrfmImm.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_PrfmLit : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.PrfmLit.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_PrfmReg : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.PrfmReg.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Prfum : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Prfum.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Rprfm : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Rprfm.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_St64b : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.St64b.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_St64bv : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.St64bv.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_St64bv0 : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.St64bv0.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Stnp : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Stnp.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_StpOffset : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.StpOffset.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_StpPost : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.StpPost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_StpPre : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.StpPre.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_StrImmPost : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.StrImmPost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_StrImmPre : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.StrImmPre.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_StrImmU : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.StrImmU.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_StrReg : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.StrReg.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_StrbImmPost : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.StrbImmPost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_StrbImmPre : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.StrbImmPre.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_StrbImmU : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.StrbImmU.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_StrbReg : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.StrbReg.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_StrhImmPost : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.StrhImmPost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_StrhImmPre : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.StrhImmPre.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_StrhImmU : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.StrhImmU.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_StrhReg : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.StrhReg.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Sttr : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Sttr.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Sttrb : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Sttrb.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Sttrh : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Sttrh.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Stur : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Stur.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Sturb : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Sturb.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LoadStore_Sturh : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Sturh.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LogicalImm_And : ∀ c ∈ (IsaWitness.Std.Forms.LogicalImm.And.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LogicalImm_Ands : ∀ c ∈ (IsaWitness.Std.Forms.LogicalImm.Ands.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LogicalImm_Eor : ∀ c ∈ (IsaWitness.Std.Forms.LogicalImm.Eor.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LogicalImm_Orr : ∀ c ∈ (IsaWitness.Std.Forms.LogicalImm.Orr.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LogicalShift_And : ∀ c ∈ (IsaWitness.Std.Forms.LogicalShift.And.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LogicalShift_Ands : ∀ c ∈ (IsaWitness.Std.Forms.LogicalShift.Ands.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LogicalShift_Bic : ∀ c ∈ (IsaWitness.Std.Forms.LogicalShift.Bic.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LogicalShift_Bics : ∀ c ∈ (IsaWitness.Std.Forms.LogicalShift.Bics.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LogicalShift_Eon : ∀ c ∈ (IsaWitness.Std.Forms.LogicalShift.Eon.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LogicalShift_Eor : ∀ c ∈ (IsaWitness.Std.Forms.LogicalShift.Eor.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LogicalShift_Orn : ∀ c ∈ (IsaWitness.Std.Forms.LogicalShift.Orn.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_LogicalShift_Orr : ∀ c ∈ (IsaWitness.Std.Forms.LogicalShift.Orr.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_MoveWide_Movk : ∀ c ∈ (IsaWitness.Std.Forms.MoveWide.Movk.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_MoveWide_Movn : ∀ c ∈ (IsaWitness.Std.Forms.MoveWide.Movn.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_MoveWide_Movz : ∀ c ∈ (IsaWitness.Std.Forms.MoveWide.Movz.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_MultiplySubLong_Smsubl : ∀ c ∈ (IsaWitness.Std.Forms.MultiplySubLong.Smsubl.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_MultiplySubLong_Umsubl : ∀ c ∈ (IsaWitness.Std.Forms.MultiplySubLong.Umsubl.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Multiply_Madd : ∀ c ∈ (IsaWitness.Std.Forms.Multiply.Madd.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Multiply_Msub : ∀ c ∈ (IsaWitness.Std.Forms.Multiply.Msub.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Multiply_Smaddl : ∀ c ∈ (IsaWitness.Std.Forms.Multiply.Smaddl.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Multiply_Smulh : ∀ c ∈ (IsaWitness.Std.Forms.Multiply.Smulh.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Multiply_Umaddl : ∀ c ∈ (IsaWitness.Std.Forms.Multiply.Umaddl.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Multiply_Umulh : ∀ c ∈ (IsaWitness.Std.Forms.Multiply.Umulh.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Reversal_Rbit : ∀ c ∈ (IsaWitness.Std.Forms.Reversal.Rbit.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Reversal_Rev : ∀ c ∈ (IsaWitness.Std.Forms.Reversal.Rev.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Reversal_Rev16 : ∀ c ∈ (IsaWitness.Std.Forms.Reversal.Rev16.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Reversal_Rev32 : ∀ c ∈ (IsaWitness.Std.Forms.Reversal.Rev32.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_Fabs : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Fabs.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_Fadd : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Fadd.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_Fccmp : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Fccmp.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_Fccmpe : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Fccmpe.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_Fcmp : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Fcmp.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_Fcmpe : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Fcmpe.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_Fcsel : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Fcsel.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_Fcvt : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Fcvt.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_Fcvtas : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Fcvtas.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtasFullScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtasFullScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtasFullVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtasFullVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtasHalfScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtasHalfScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtasHalfVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtasHalfVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_Fcvtau : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Fcvtau.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtauFullScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtauFullScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtauFullVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtauFullVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtauHalfScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtauHalfScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtauHalfVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtauHalfVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_Fcvtl : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Fcvtl.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_Fcvtms : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Fcvtms.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtmsFullScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtmsFullScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtmsFullVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtmsFullVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtmsHalfScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtmsHalfScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtmsHalfVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtmsHalfVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_Fcvtmu : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Fcvtmu.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtmuFullScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtmuFullScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtmuFullVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtmuFullVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtmuHalfScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtmuHalfScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtmuHalfVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtmuHalfVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_Fcvtn : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Fcvtn.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_Fcvtns : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Fcvtns.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtnsFullScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtnsFullScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtnsFullVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtnsFullVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtnsHalfScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtnsHalfScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtnsHalfVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtnsHalfVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_Fcvtnu : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Fcvtnu.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtnuFullScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtnuFullScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtnuFullVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtnuFullVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtnuHalfScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtnuHalfScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtnuHalfVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtnuHalfVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_Fcvtps : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Fcvtps.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtpsFullScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtpsFullScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtpsFullVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtpsFullVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtpsHalfScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtpsHalfScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtpsHalfVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtpsHalfVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_Fcvtpu : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Fcvtpu.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtpuFullScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtpuFullScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtpuFullVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtpuFullVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtpuHalfScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtpuHalfScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtpuHalfVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtpuHalfVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtxnScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtxnScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtxnVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtxnVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_Fcvtzs : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Fcvtzs.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtzsFullScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtzsFullScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtzsFullVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtzsFullVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtzsHalfScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtzsHalfScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtzsHalfVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtzsHalfVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_Fcvtzu : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Fcvtzu.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtzuFullScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtzuFullScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtzuFullVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtzuFullVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtzuHalfScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtzuHalfScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FcvtzuHalfVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FcvtzuHalfVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_Fdiv : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Fdiv.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_Fjcvtzs : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Fjcvtzs.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_Fmadd : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Fmadd.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_Fmov : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Fmov.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FmovGen : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FmovGen.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FmovImm : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FmovImm.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_Fmul : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Fmul.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_Fneg : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Fneg.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FromIntScaled_Scvtf : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FromIntScaled.Scvtf.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_FromIntScaled_Ucvtf : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.FromIntScaled.Ucvtf.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_Fsub : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Fsub.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_MinMax_Fmax : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.MinMax.Fmax.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_MinMax_Fmaxnm : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.MinMax.Fmaxnm.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_MinMax_Fmin : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.MinMax.Fmin.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_MinMax_Fminnm : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.MinMax.Fminnm.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_NegatedArithmetic_Fmsub : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.NegatedArithmetic.Fmsub.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_NegatedArithmetic_Fnmadd : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.NegatedArithmetic.Fnmadd.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_NegatedArithmetic_Fnmsub : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.NegatedArithmetic.Fnmsub.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_NegatedArithmetic_Fnmul : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.NegatedArithmetic.Fnmul.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_ScalarRoundIntegralN_Frint32x : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_ScalarRoundIntegralN_Frint32z : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_ScalarRoundIntegralN_Frint64x : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_ScalarRoundIntegralN_Frint64z : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_ScalarRoundIntegral_FrintA : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegral.FrintA.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_ScalarRoundIntegral_FrintI : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegral.FrintI.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_ScalarRoundIntegral_FrintM : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegral.FrintM.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_ScalarRoundIntegral_FrintN : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegral.FrintN.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_ScalarRoundIntegral_FrintP : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegral.FrintP.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_ScalarRoundIntegral_FrintX : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegral.FrintX.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_ScalarRoundIntegral_FrintZ : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegral.FrintZ.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_Scvtf : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Scvtf.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_SimdRoundIntegralN_Frint32x : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegralN.Frint32x.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_SimdRoundIntegralN_Frint32z : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegralN.Frint32z.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_SimdRoundIntegralN_Frint64x : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegralN.Frint64x.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_SimdRoundIntegralN_Frint64z : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegralN.Frint64z.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_SimdRoundIntegral_FrintAHalf : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_SimdRoundIntegral_FrintAVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegral.FrintAVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_SimdRoundIntegral_FrintIHalf : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_SimdRoundIntegral_FrintIVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegral.FrintIVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_SimdRoundIntegral_FrintMHalf : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_SimdRoundIntegral_FrintMVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegral.FrintMVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_SimdRoundIntegral_FrintNHalf : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_SimdRoundIntegral_FrintNVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegral.FrintNVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_SimdRoundIntegral_FrintPHalf : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_SimdRoundIntegral_FrintPVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegral.FrintPVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_SimdRoundIntegral_FrintXHalf : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_SimdRoundIntegral_FrintXVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegral.FrintXVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_SimdRoundIntegral_FrintZHalf : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_SimdRoundIntegral_FrintZVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdRoundIntegral.FrintZVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_SimdScaledFromFixed_ScvtfScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_SimdScaledFromFixed_ScvtfVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_SimdScaledFromFixed_UcvtfScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_SimdScaledFromFixed_UcvtfVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_SimdScaledToFixed_FcvtzsScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_SimdScaledToFixed_FcvtzsVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_SimdScaledToFixed_FcvtzuScalar : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_SimdScaledToFixed_FcvtzuVector : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_SimdUnscaledFromFixed_ScvtfScalarFloat : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_SimdUnscaledFromFixed_ScvtfScalarHalf : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_SimdUnscaledFromFixed_ScvtfVectorFloat : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_SimdUnscaledFromFixed_ScvtfVectorHalf : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_SimdUnscaledFromFixed_UcvtfScalarFloat : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_SimdUnscaledFromFixed_UcvtfScalarHalf : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_SimdUnscaledFromFixed_UcvtfVectorFloat : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_SimdUnscaledFromFixed_UcvtfVectorHalf : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_ToIntScaled_Fcvtzs : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.ToIntScaled.Fcvtzs.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_ToIntScaled_Fcvtzu : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.ToIntScaled.Fcvtzu.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_ScalarFP_Ucvtf : ∀ c ∈ (IsaWitness.Std.Forms.ScalarFP.Ucvtf.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdFpImmediate_LdrPost : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpImmediate.LdrPost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdFpImmediate_LdrPre : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpImmediate.LdrPre.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdFpImmediate_Ldur : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpImmediate.Ldur.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdFpImmediate_StrPost : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpImmediate.StrPost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdFpImmediate_StrPre : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpImmediate.StrPre.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdFpImmediate_Stur : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpImmediate.Stur.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdFpLiteral : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpLiteral.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdFpOrdered_Ldapur : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpOrdered.Ldapur.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdFpOrdered_Stlur : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpOrdered.Stlur.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdFpPair_Ldnp : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpPair.Ldnp.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdFpPair_LdpOffset : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpPair.LdpOffset.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdFpPair_LdpPost : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpPair.LdpPost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdFpPair_LdpPre : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpPair.LdpPre.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdFpPair_Stnp : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpPair.Stnp.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdFpPair_StpOffset : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpPair.StpOffset.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdFpPair_StpPost : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpPair.StpPost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdFpPair_StpPre : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpPair.StpPre.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdFpRegister_Ldr : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpRegister.Ldr.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdFpRegister_Str : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpRegister.Str.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdFpUnsigned_Ldr : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpUnsigned.Ldr.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdFpUnsigned_Str : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpUnsigned.Str.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_Ld1 : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.Ld1.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_Ld1Lane : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.Ld1Lane.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_Ld1LanePost : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.Ld1LanePost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_Ld1MultiplePost : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.Ld1MultiplePost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_Ld1Replicate : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.Ld1Replicate.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_Ld1ReplicatePost : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.Ld1ReplicatePost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_Ld2 : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.Ld2.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_Ld2Lane : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.Ld2Lane.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_Ld2LanePost : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.Ld2LanePost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_Ld2MultiplePost : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.Ld2MultiplePost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_Ld2Replicate : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.Ld2Replicate.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_Ld2ReplicatePost : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.Ld2ReplicatePost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_Ld3 : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.Ld3.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_Ld3Lane : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.Ld3Lane.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_Ld3LanePost : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.Ld3LanePost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_Ld3MultiplePost : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.Ld3MultiplePost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_Ld3Replicate : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.Ld3Replicate.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_Ld3ReplicatePost : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.Ld3ReplicatePost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_Ld4 : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.Ld4.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_Ld4Lane : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.Ld4Lane.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_Ld4LanePost : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.Ld4LanePost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_Ld4MultiplePost : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.Ld4MultiplePost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_Ld4Replicate : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.Ld4Replicate.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_Ld4ReplicatePost : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.Ld4ReplicatePost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_St1 : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.St1.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_St1Lane : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.St1Lane.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_St1LanePost : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.St1LanePost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_St1MultiplePost : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.St1MultiplePost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_St2 : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.St2.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_St2Lane : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.St2Lane.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_St2LanePost : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.St2LanePost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_St2MultiplePost : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.St2MultiplePost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_St3 : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.St3.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_St3Lane : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.St3Lane.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_St3LanePost : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.St3LanePost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_St3MultiplePost : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.St3MultiplePost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_St4 : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.St4.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_St4Lane : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.St4Lane.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_St4LanePost : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.St4LanePost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SimdStructure_St4MultiplePost : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.St4MultiplePost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SubtractPointer_Subp : ∀ c ∈ (IsaWitness.Std.Forms.SubtractPointer.Subp.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_SubtractPointer_Subps : ∀ c ∈ (IsaWitness.Std.Forms.SubtractPointer.Subps.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_Sve_Cntd : ∀ c ∈ (IsaWitness.Std.Forms.Sve.Cntd.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_System_Autia : ∀ c ∈ (IsaWitness.Std.Forms.System.Autia.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_System_Autib : ∀ c ∈ (IsaWitness.Std.Forms.System.Autib.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_System_Brk : ∀ c ∈ (IsaWitness.Std.Forms.System.Brk.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_System_Dcps1_full : ∀ c ∈ (IsaWitness.Std.Forms.System.Dcps1.fullWitness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_System_Dcps2_full : ∀ c ∈ (IsaWitness.Std.Forms.System.Dcps2.fullWitness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_System_Dcps3_full : ∀ c ∈ (IsaWitness.Std.Forms.System.Dcps3.fullWitness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_System_Dmb : ∀ c ∈ (IsaWitness.Std.Forms.System.Dmb.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_System_DsbNxs : ∀ c ∈ (IsaWitness.Std.Forms.System.DsbNxs.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_System_Hint : ∀ c ∈ (IsaWitness.Std.Forms.System.Hint.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_System_Hlt : ∀ c ∈ (IsaWitness.Std.Forms.System.Hlt.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_System_Isb : ∀ c ∈ (IsaWitness.Std.Forms.System.Isb.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_System_Mrs_full : ∀ c ∈ (IsaWitness.Std.Forms.System.Mrs.fullWitness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_System_MsrImmediate_full : ∀ c ∈ (IsaWitness.Std.Forms.System.MsrImmediate.fullWitness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_System_Msr_full : ∀ c ∈ (IsaWitness.Std.Forms.System.Msr.fullWitness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_System_PaciaHint : ∀ c ∈ (IsaWitness.Std.Forms.System.PaciaHint.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_System_PacibHint : ∀ c ∈ (IsaWitness.Std.Forms.System.PacibHint.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_System_Svc : ∀ c ∈ (IsaWitness.Std.Forms.System.Svc.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_System_Sys_full : ∀ c ∈ (IsaWitness.Std.Forms.System.Sys.fullWitness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_System_Sysl_full : ∀ c ∈ (IsaWitness.Std.Forms.System.Sysl.fullWitness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_System_Sysp_full : ∀ c ∈ (IsaWitness.Std.Forms.System.Sysp.fullWitness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_System_Wfet_full : ∀ c ∈ (IsaWitness.Std.Forms.System.Wfet.fullWitness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_System_Wfit_full : ∀ c ∈ (IsaWitness.Std.Forms.System.Wfit.fullWitness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_System_XpacHint : ∀ c ∈ (IsaWitness.Std.Forms.System.XpacHint.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VariableShift_Asrv : ∀ c ∈ (IsaWitness.Std.Forms.VariableShift.Asrv.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VariableShift_Lslv : ∀ c ∈ (IsaWitness.Std.Forms.VariableShift.Lslv.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VariableShift_Lsrv : ∀ c ∈ (IsaWitness.Std.Forms.VariableShift.Lsrv.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VariableShift_Rorv : ∀ c ∈ (IsaWitness.Std.Forms.VariableShift.Rorv.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_AbsScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.AbsScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_AbsVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.AbsVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_AddScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.AddScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_AddVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.AddVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Addhn : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Addhn.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_AddpScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.AddpScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_AddpVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.AddpVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Addv : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Addv.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Cls : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Cls.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Clz : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Clz.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_CmeqReg : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.CmeqReg.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_CmeqRegScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.CmeqRegScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_CmeqZero : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.CmeqZero.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_CmeqZeroScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.CmeqZeroScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_CmgeReg : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.CmgeReg.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_CmgeRegScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.CmgeRegScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_CmgeZero : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.CmgeZero.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_CmgeZeroScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.CmgeZeroScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_CmgtReg : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.CmgtReg.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_CmgtRegScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.CmgtRegScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_CmgtZero : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.CmgtZero.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_CmgtZeroScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.CmgtZeroScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Cmhi : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Cmhi.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_CmhiScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.CmhiScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Cmhs : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Cmhs.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_CmhsScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.CmhsScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_CmleZero : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.CmleZero.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_CmleZeroScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.CmleZeroScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_CmltZero : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.CmltZero.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_CmltZeroScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.CmltZeroScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Cmtst : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Cmtst.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_CmtstScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.CmtstScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Cnt : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Cnt.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_MlaElement : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.MlaElement.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_MlaVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.MlaVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_MlsElement : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.MlsElement.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_MlsVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.MlsVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_MulElement : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.MulElement.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_MulVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.MulVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_NegScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.NegScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_NegVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.NegVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_PmulVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.PmulVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Raddhn : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Raddhn.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Rbit : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Rbit.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Rev16 : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Rev16.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Rev32 : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Rev32.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Rev64 : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Rev64.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Rshrn : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Rshrn.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Rsubhn : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Rsubhn.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SabaVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SabaVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SabalVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SabalVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SabdVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SabdVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SabdlVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SabdlVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Sadalp : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Sadalp.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Saddl : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Saddl.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Saddlp : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Saddlp.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Saddlv : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Saddlv.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Saddw : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Saddw.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SdotElement : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SdotElement.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SdotVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SdotVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_ShaddVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.ShaddVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_ShlScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.ShlScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_ShlVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.ShlVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Shll : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Shll.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Shrn : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Shrn.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_ShsubVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.ShsubVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SliScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SliScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SliVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SliVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SmaxVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SmaxVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Smaxp : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Smaxp.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Smaxv : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Smaxv.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SminVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SminVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Sminp : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Sminp.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Sminv : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Sminv.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SmlalElement : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SmlalElement.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SmlalVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SmlalVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SmlslElement : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SmlslElement.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SmlslVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SmlslVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Smmla : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Smmla.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SmullElement : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SmullElement.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SmullVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SmullVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqabsScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqabsScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqabsVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqabsVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqaddScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqaddScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqaddVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqaddVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqdmlalIndexedScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqdmlalIndexedScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqdmlalIndexedVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqdmlalIndexedVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqdmlalScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqdmlalScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqdmlalVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqdmlalVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqdmlslIndexedScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqdmlslIndexedScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqdmlslIndexedVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqdmlslIndexedVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqdmlslScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqdmlslScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqdmlslVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqdmlslVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqdmulhElementScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqdmulhElementScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqdmulhElementVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqdmulhElementVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqdmulhScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqdmulhScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqdmulhVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqdmulhVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqdmullIndexedScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqdmullIndexedScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqdmullIndexedVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqdmullIndexedVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqdmullScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqdmullScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqdmullVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqdmullVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqnegScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqnegScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqnegVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqnegVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqrdmlahElementScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqrdmlahElementScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqrdmlahElementVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqrdmlahElementVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqrdmlahScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqrdmlahScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqrdmlahVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqrdmlahVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqrdmlshElementScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqrdmlshElementScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqrdmlshElementVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqrdmlshElementVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqrdmlshScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqrdmlshScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqrdmlshVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqrdmlshVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqrdmulhElementScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqrdmulhElementScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqrdmulhElementVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqrdmulhElementVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqrdmulhScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqrdmulhScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqrdmulhVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqrdmulhVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqrshlScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqrshlScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqrshlVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqrshlVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqrshrnScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqrshrnScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqrshrnVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqrshrnVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqrshrunScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqrshrunScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqrshrunVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqrshrunVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqshlImmediateScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqshlImmediateScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqshlImmediateVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqshlImmediateVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqshlScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqshlScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqshlVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqshlVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqshluImmediateScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqshluImmediateScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqshluImmediateVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqshluImmediateVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqshrnScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqshrnScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqshrnVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqshrnVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqshrunScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqshrunScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqshrunVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqshrunVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqsubScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqsubScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqsubVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqsubVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqxtnScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqxtnScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqxtnVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqxtnVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqxtunScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqxtunScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SqxtunVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SqxtunVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SrhaddVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SrhaddVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SriScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SriScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SriVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SriVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SrshlScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SrshlScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SrshlVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SrshlVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SrshrScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SrshrScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SrshrVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SrshrVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SrsraScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SrsraScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SrsraVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SrsraVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SshlScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SshlScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SshlVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SshlVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Sshll : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Sshll.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SshrScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SshrScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SshrVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SshrVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SsraScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SsraScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SsraVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SsraVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Ssubl : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Ssubl.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Ssubw : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Ssubw.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SubScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SubScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SubVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SubVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Subhn : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Subhn.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SudotElement : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SudotElement.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SuqaddScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SuqaddScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_SuqaddVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.SuqaddVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UabaVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UabaVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UabalVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UabalVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UabdVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UabdVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UabdlVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UabdlVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Uadalp : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Uadalp.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Uaddl : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Uaddl.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Uaddlp : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Uaddlp.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Uaddlv : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Uaddlv.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Uaddw : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Uaddw.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UdotElement : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UdotElement.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UdotVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UdotVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UhaddVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UhaddVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UhsubVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UhsubVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UmaxVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UmaxVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Umaxp : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Umaxp.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Umaxv : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Umaxv.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UminVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UminVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Uminp : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Uminp.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Uminv : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Uminv.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UmlalElement : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UmlalElement.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UmlalVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UmlalVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UmlslElement : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UmlslElement.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UmlslVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UmlslVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Ummla : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Ummla.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UmullElement : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UmullElement.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UmullVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UmullVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UqaddScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UqaddScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UqaddVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UqaddVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UqrshlScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UqrshlScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UqrshlVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UqrshlVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UqrshrnScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UqrshrnScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UqrshrnVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UqrshrnVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UqshlImmediateScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UqshlImmediateScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UqshlImmediateVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UqshlImmediateVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UqshlScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UqshlScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UqshlVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UqshlVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UqshrnScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UqshrnScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UqshrnVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UqshrnVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UqsubScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UqsubScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UqsubVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UqsubVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UqxtnScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UqxtnScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UqxtnVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UqxtnVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Urecpe : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Urecpe.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UrhaddVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UrhaddVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UrshlScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UrshlScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UrshlVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UrshlVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UrshrScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UrshrScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UrshrVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UrshrVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Ursqrte : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Ursqrte.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UrsraScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UrsraScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UrsraVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UrsraVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UsdotElement : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UsdotElement.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UsdotVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UsdotVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Ushl : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Ushl.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UshlScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UshlScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Ushll : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Ushll.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UshrScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UshrScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UshrVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UshrVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Usmmla : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Usmmla.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UsqaddScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UsqaddScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UsqaddVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UsqaddVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UsraScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UsraScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_UsraVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.UsraVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Usubl : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Usubl.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Usubw : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Usubw.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorArithmetic_Xtn : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Xtn.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorLogical_And : ∀ c ∈ (IsaWitness.Std.Forms.VectorLogical.And.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorLogical_BicImm : ∀ c ∈ (IsaWitness.Std.Forms.VectorLogical.BicImm.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorLogical_BicReg : ∀ c ∈ (IsaWitness.Std.Forms.VectorLogical.BicReg.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorLogical_Bif : ∀ c ∈ (IsaWitness.Std.Forms.VectorLogical.Bif.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorLogical_Bit : ∀ c ∈ (IsaWitness.Std.Forms.VectorLogical.Bit.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorLogical_Bsl : ∀ c ∈ (IsaWitness.Std.Forms.VectorLogical.Bsl.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorLogical_Eor : ∀ c ∈ (IsaWitness.Std.Forms.VectorLogical.Eor.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorLogical_FmovHalfImmediate : ∀ c ∈ (IsaWitness.Std.Forms.VectorLogical.FmovHalfImmediate.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorLogical_FmovImmediate : ∀ c ∈ (IsaWitness.Std.Forms.VectorLogical.FmovImmediate.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorLogical_Movi : ∀ c ∈ (IsaWitness.Std.Forms.VectorLogical.Movi.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorLogical_Mvni : ∀ c ∈ (IsaWitness.Std.Forms.VectorLogical.Mvni.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorLogical_Not : ∀ c ∈ (IsaWitness.Std.Forms.VectorLogical.Not.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorLogical_Orn : ∀ c ∈ (IsaWitness.Std.Forms.VectorLogical.Orn.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorLogical_OrrImm : ∀ c ∈ (IsaWitness.Std.Forms.VectorLogical.OrrImm.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorLogical_OrrReg : ∀ c ∈ (IsaWitness.Std.Forms.VectorLogical.OrrReg.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorPermute_Ext : ∀ c ∈ (IsaWitness.Std.Forms.VectorPermute.Ext.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorPermute_Trn1 : ∀ c ∈ (IsaWitness.Std.Forms.VectorPermute.Trn1.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorPermute_Trn2 : ∀ c ∈ (IsaWitness.Std.Forms.VectorPermute.Trn2.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorPermute_Uzp1 : ∀ c ∈ (IsaWitness.Std.Forms.VectorPermute.Uzp1.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorPermute_Uzp2 : ∀ c ∈ (IsaWitness.Std.Forms.VectorPermute.Uzp2.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorPermute_Zip1 : ∀ c ∈ (IsaWitness.Std.Forms.VectorPermute.Zip1.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorPermute_Zip2 : ∀ c ∈ (IsaWitness.Std.Forms.VectorPermute.Zip2.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorTransfer_DupGeneral : ∀ c ∈ (IsaWitness.Std.Forms.VectorTransfer.DupGeneral.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorTransfer_DupScalar : ∀ c ∈ (IsaWitness.Std.Forms.VectorTransfer.DupScalar.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorTransfer_DupVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorTransfer.DupVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorTransfer_InsGeneral : ∀ c ∈ (IsaWitness.Std.Forms.VectorTransfer.InsGeneral.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorTransfer_InsVector : ∀ c ∈ (IsaWitness.Std.Forms.VectorTransfer.InsVector.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorTransfer_Smov : ∀ c ∈ (IsaWitness.Std.Forms.VectorTransfer.Smov.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorTransfer_Tbl : ∀ c ∈ (IsaWitness.Std.Forms.VectorTransfer.Tbl.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorTransfer_Tbx : ∀ c ∈ (IsaWitness.Std.Forms.VectorTransfer.Tbx.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
  q_VectorTransfer_Umov : ∀ c ∈ (IsaWitness.Std.Forms.VectorTransfer.Umov.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)

end

end IsaWitness.Std.Cycle.Proof.S3CensusSlow
