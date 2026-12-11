module
public import IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
public import IsaWitness.Std.Cycle.Proof.S3CensusDefectScope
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

import IsaWitness.Std.Cycle.Proof.S3CensusSlow
import IsaWitness.Std.Cycle.Proof.S3CallsQLS0
import IsaWitness.Std.Cycle.Proof.S3CallsQLS1
import IsaWitness.Std.Cycle.Proof.S3CallsQLS2
import IsaWitness.Std.Cycle.Proof.S3CallsQLS3
import IsaWitness.Std.Cycle.Proof.S3CallsQLS4
import IsaWitness.Std.Cycle.Proof.S3CallsQLS5
import IsaWitness.Std.Cycle.Proof.S3CallsQLS6
import IsaWitness.Std.Cycle.Proof.S3CallsQLS7
import IsaWitness.Std.Cycle.Proof.S3CallsQLS8
import IsaWitness.Std.Cycle.Proof.S3CallsQLS9
import IsaWitness.Std.Cycle.Proof.S3CallsQLS10
import IsaWitness.Std.Cycle.Proof.S3CallsQLS11
import IsaWitness.Std.Cycle.Proof.S3CallsQLS12
import IsaWitness.Std.Cycle.Proof.S3CallsQLS13
import IsaWitness.Std.Cycle.Proof.S3CallsQLS14
import IsaWitness.Std.Cycle.Proof.S3CallsQLS15
import IsaWitness.Std.Cycle.Proof.S3CallsQLS16
import IsaWitness.Std.Cycle.Proof.S3CallsQLS17
import IsaWitness.Std.Cycle.Proof.S3CallsQLS18
import IsaWitness.Std.Cycle.Proof.S3CallsQLS19
import IsaWitness.Std.Cycle.Proof.S3CallsQLS20
import IsaWitness.Std.Cycle.Proof.S3CallsQLS21
import IsaWitness.Std.Cycle.Proof.S3CallsQLS22
import IsaWitness.Std.Cycle.Proof.S3CallsQLS23
import IsaWitness.Std.Cycle.Proof.S3CallsQLS24
import IsaWitness.Std.Cycle.Proof.S3CallsQLS25
import IsaWitness.Std.Cycle.Proof.S3CallsQLS26
import IsaWitness.Std.Cycle.Proof.S3CallsQLS27
import IsaWitness.Std.Cycle.Proof.S3CallsQLS28
import IsaWitness.Std.Cycle.Proof.S3CallsQLS29
import IsaWitness.Std.Cycle.Proof.S3CallsQLS30
import IsaWitness.Std.Cycle.Proof.S3CallsQLS31
import IsaWitness.Std.Cycle.Proof.S3CallsQLS32
import IsaWitness.Std.Cycle.Proof.S3CallsQLS33
import IsaWitness.Std.Cycle.Proof.S3CallsQLS34
import IsaWitness.Std.Cycle.Proof.S3CallsQLS35
import IsaWitness.Std.Cycle.Proof.S3CallsQLS36
import IsaWitness.Std.Cycle.Proof.S3CallsQLS37
import IsaWitness.Std.Cycle.Proof.S3CallsQLS38
import IsaWitness.Std.Cycle.Proof.S3CallsQLS39
import IsaWitness.Std.Cycle.Proof.S3CallsQLS40
import IsaWitness.Std.Cycle.Proof.S3CallsQLS41
import IsaWitness.Std.Cycle.Proof.S3CallsQLS42
import IsaWitness.Std.Cycle.Proof.S3CallsQLS43
import IsaWitness.Std.Cycle.Proof.S3CallsQLS44
import IsaWitness.Std.Cycle.Proof.S3CallsQLS45
import IsaWitness.Std.Cycle.Proof.S3CallsQLS46
import IsaWitness.Std.Cycle.Proof.S3CallsQLS47
import IsaWitness.Std.Cycle.Proof.S3CallsQLS48
import IsaWitness.Std.Cycle.Proof.S3CallsQLS49
import IsaWitness.Std.Cycle.Proof.S3CallsQLS50
import IsaWitness.Std.Cycle.Proof.S3CallsQLS51
import IsaWitness.Std.Cycle.Proof.S3CallsQLS52
import IsaWitness.Std.Cycle.Proof.S3CallsQLS53
import IsaWitness.Std.Cycle.Proof.S3CallsQLS54
import IsaWitness.Std.Cycle.Proof.S3CallsQLS55
import IsaWitness.Std.Cycle.Proof.S3CallsQLS56
import IsaWitness.Std.Cycle.Proof.S3CallsQLS57
import IsaWitness.Std.Cycle.Proof.S3CallsQLS58
import IsaWitness.Std.Cycle.Proof.S3CallsQLS59
import IsaWitness.Std.Cycle.Proof.S3CallsQLS60
import IsaWitness.Std.Cycle.Proof.S3CallsQLS61
import IsaWitness.Std.Cycle.Proof.S3CallsQLS62
import IsaWitness.Std.Cycle.Proof.S3CallsQLS63
import IsaWitness.Std.Cycle.Proof.S3CallsQLS64
import IsaWitness.Std.Cycle.Proof.S3CallsQLS65
import IsaWitness.Std.Cycle.Proof.S3CallsQLS66
import IsaWitness.Std.Cycle.Proof.S3CallsQLS67
import IsaWitness.Std.Cycle.Proof.S3CallsQLS68
import IsaWitness.Std.Cycle.Proof.S3CallsQLS69
import IsaWitness.Std.Cycle.Proof.S3CallsQLS70
import IsaWitness.Std.Cycle.Proof.S3CallsQLS71
import IsaWitness.Std.Cycle.Proof.S3CallsQLS72
import IsaWitness.Std.Cycle.Proof.S3CallsQLS73
import IsaWitness.Std.Cycle.Proof.S3CallsQLS74
import IsaWitness.Std.Cycle.Proof.S3CallsQLS75
import IsaWitness.Std.Cycle.Proof.S3CallsQLS76
import IsaWitness.Std.Cycle.Proof.S3CallsQLS77
import IsaWitness.Std.Cycle.Proof.S3CallsQLS78
import IsaWitness.Std.Cycle.Proof.S3CallsQLS79
import IsaWitness.Std.Cycle.Proof.S3CallsQLS80
import IsaWitness.Std.Cycle.Proof.S3CallsQLS81
import IsaWitness.Std.Cycle.Proof.S3CallsQLS82
import IsaWitness.Std.Cycle.Proof.S3CallsQLS83
import IsaWitness.Std.Cycle.Proof.S3CallsQLS84
import IsaWitness.Std.Cycle.Proof.S3CallsQLS85
import IsaWitness.Std.Cycle.Proof.S3CallsQLS86
import IsaWitness.Std.Cycle.Proof.S3CallsQLS87
import IsaWitness.Std.Cycle.Proof.S3CallsQLS88
import IsaWitness.Std.Cycle.Proof.S3CallsQLS89
import IsaWitness.Std.Cycle.Proof.S3CallsQLS90
import IsaWitness.Std.Cycle.Proof.S3CallsQLS91
import IsaWitness.Std.Cycle.Proof.S3CallsQLS92
import IsaWitness.Std.Cycle.Proof.S3CallsQLS93
import IsaWitness.Std.Cycle.Proof.S3CallsQLS101
import IsaWitness.Std.Cycle.Proof.S3CallsQLS102
import IsaWitness.Std.Cycle.Proof.S3CallsQLS103
import IsaWitness.Std.Cycle.Proof.S3CallsQLS104
import IsaWitness.Std.Cycle.Proof.S3CallsQLS106
import IsaWitness.Std.Cycle.Proof.S3CallsQLS107
import IsaWitness.Std.Cycle.Proof.S3CallsQLS109
import IsaWitness.Std.Cycle.Proof.S3CallsQLS111
import IsaWitness.Std.Cycle.Proof.S3CallsQLS112
import IsaWitness.Std.Cycle.Proof.S3CallsQLS114
import IsaWitness.Std.Cycle.Proof.S3CallsQLS116
import IsaWitness.Std.Cycle.Proof.S3CallsQLS117
import IsaWitness.Std.Cycle.Proof.S3CallsQLS118
import IsaWitness.Std.Cycle.Proof.S3CallsQLS119
import IsaWitness.Std.Cycle.Proof.S3CallsQLS121
import IsaWitness.Std.Cycle.Proof.S3CallsQLS124
import IsaWitness.Std.Cycle.Proof.S3CallsQLS125
import IsaWitness.Std.Cycle.Proof.S3CallsQLS127
import IsaWitness.Std.Cycle.Proof.S3CallsQLS128
import IsaWitness.Std.Cycle.Proof.S3CallsQLS130
import IsaWitness.Std.Cycle.Proof.S3CallsQLS131
import IsaWitness.Std.Cycle.Proof.S3CallsQLS132
import IsaWitness.Std.Cycle.Proof.S3CallsQLS134
import IsaWitness.Std.Cycle.Proof.S3CallsQLS135
import IsaWitness.Std.Cycle.Proof.S3CallsQLS137
import IsaWitness.Std.Cycle.Proof.S3CallsQLS138
import IsaWitness.Std.Cycle.Proof.S3CallsQLS139
import IsaWitness.Std.Cycle.Proof.S3CallsQLS140
import IsaWitness.Std.Cycle.Proof.S3CallsQLS141
import IsaWitness.Std.Cycle.Proof.S3CallsQLS144
import IsaWitness.Std.Cycle.Proof.S3CallsQLS145
import IsaWitness.Std.Cycle.Proof.S3CallsQLS148
import IsaWitness.Std.Cycle.Proof.S3CallsQLS149
import IsaWitness.Std.Cycle.Proof.S3CallsQLS152
import IsaWitness.Std.Cycle.Proof.S3CallsQLS155
import IsaWitness.Std.Cycle.Proof.S3CallsQLS156
import IsaWitness.Std.Cycle.Proof.S3CallsQLS157
import IsaWitness.Std.Cycle.Proof.S3CallsQLS159
import IsaWitness.Std.Cycle.Proof.S3CallsQLS160
import IsaWitness.Std.Cycle.Proof.S3CallsQLS161
import IsaWitness.Std.Cycle.Proof.S3CallsQLS163
import IsaWitness.Std.Cycle.Proof.S3CallsQLS164
import IsaWitness.Std.Cycle.Proof.S3CallsQLS165
import IsaWitness.Std.Cycle.Proof.S3CallsQLS166
import IsaWitness.Std.Cycle.Proof.S3CallsQLS168
import IsaWitness.Std.Cycle.Proof.S3CallsQLS169
import IsaWitness.Std.Cycle.Proof.S3CallsQLS170
import IsaWitness.Std.Cycle.Proof.S3CallsQLS172
import IsaWitness.Std.Cycle.Proof.S3CallsQLS175
import IsaWitness.Std.Cycle.Proof.S3CallsQLS178
import IsaWitness.Std.Cycle.Proof.S3CallsQLS179
import IsaWitness.Std.Cycle.Proof.S3CallsQLS180
import IsaWitness.Std.Cycle.Proof.S3CallsQLS181
import IsaWitness.Std.Cycle.Proof.S3CallsQLS200
import IsaWitness.Std.Cycle.Proof.S3CallsQLS201
import IsaWitness.Std.Cycle.Proof.S3CallsQLS202
import IsaWitness.Std.Cycle.Proof.S3CallsQLS205
import IsaWitness.Std.Cycle.Proof.S3CallsQLS209
import IsaWitness.Std.Cycle.Proof.S3CallsQLS212
import IsaWitness.Std.Cycle.Proof.S3CallsQLS215
import IsaWitness.Std.Cycle.Proof.S3CallsQLS218
import IsaWitness.Std.Cycle.Proof.S3CallsQLS220
import IsaWitness.Std.Cycle.Proof.S3CallsQLS222
import IsaWitness.Std.Cycle.Proof.S3CallsQLS223
import IsaWitness.Std.Cycle.Proof.S3CallsQLS225
import IsaWitness.Std.Cycle.Proof.S3CallsQLS227
import IsaWitness.Std.Cycle.Proof.S3CallsQLS229

open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof

example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDCLR.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDCLR
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDCLR
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.STLURB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_STLURB
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_STLURB
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrImmPre.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrImmPre
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrImmPre
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.PrfmReg.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_PrfmReg
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_PrfmReg
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Rprfm.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Rprfm
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Rprfm
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.CASH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_CASH
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_CASH
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ldtrh.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ldtrh
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ldtrh
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDSMAXH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDSMAXH
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDSMAXH
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.STLLRB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_STLLRB
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_STLLRB
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrshImmPost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrshImmPost
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrshImmPost
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ldtrsb.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ldtrsb
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ldtrsb
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDSMIN.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDSMIN
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDSMIN
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.STLLRH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_STLLRH
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_STLLRH
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrshImmPre.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrshImmPre
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrshImmPre
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ldtrsh.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ldtrsh
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ldtrsh
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDSMINB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDSMINB
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDSMINB
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.STLR.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_STLR
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_STLR
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrshImmU.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrshImmU
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrshImmU
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ldtrsw.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ldtrsw
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ldtrsw
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Sttr.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Sttr
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Sttr
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Sttrb.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Sttrb
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Sttrb
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Sttrh.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Sttrh
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Sttrh
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDUMAXH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDUMAXH
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDUMAXH
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.StrImmPost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_StrImmPost
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_StrImmPost
example : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpImmediate.Ldur.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdFpImmediate_Ldur
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdFpImmediate_Ldur
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDCLRB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDCLRB
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDCLRB
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.STLURH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_STLURH
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_STLURH
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDCLRP.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDCLRP
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDCLRP
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrImmU.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrImmU
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrImmU
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.StrReg.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_StrReg
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_StrReg
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.SWP.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_SWP
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_SWP
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDAPR.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_LDAPR
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_LDAPR
example : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpImmediate.LdrPost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdFpImmediate_LdrPost
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdFpImmediate_LdrPost
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.StrbImmPre.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_StrbImmPre
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_StrbImmPre
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ldurh.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ldurh
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ldurh
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.PrfmImm.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_PrfmImm
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_PrfmImm
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.St64b.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_St64b
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_St64b
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDAPR_WB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_LDAPR_WB
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_LDAPR_WB
example : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpImmediate.LdrPre.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdFpImmediate_LdrPre
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdFpImmediate_LdrPre
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.StrbImmU.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_StrbImmU
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_StrbImmU
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ldursb.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ldursb
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ldursb
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.St64bv.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_St64bv
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_St64bv
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDAPRB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_LDAPRB
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_LDAPRB
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.St64bv0.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_St64bv0
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_St64bv0
example : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpImmediate.StrPost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdFpImmediate_StrPost
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdFpImmediate_StrPost
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.StrhImmPre.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_StrhImmPre
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_StrhImmPre
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ldursw.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ldursw
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ldursw
example : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpImmediate.StrPre.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdFpImmediate_StrPre
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdFpImmediate_StrPre
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.StrhImmU.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_StrhImmU
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_StrhImmU
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Prfum.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Prfum
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Prfum
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_LDAPURB
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_LDAPURB
example : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpUnsigned.Str.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdFpUnsigned_Str
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdFpUnsigned_Str
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrReg.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrReg
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrReg
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Stur.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Stur
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Stur
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrLit.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrLit
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrLit
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrbReg.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrbReg
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrbReg
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Sturb.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Sturb
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Sturb
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrswLit.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrswLit
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrswLit
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrhReg.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrhReg
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrhReg
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Sturh.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Sturh
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Sturh
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.PrfmLit.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_PrfmLit
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_PrfmLit
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrsbReg.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrsbReg
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrsbReg
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.StrbReg.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_StrbReg
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_StrbReg
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.SWPB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_SWPB
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_SWPB
example : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpLiteral.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdFpLiteral
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdFpLiteral
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrshReg.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrshReg
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrshReg
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDADDH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDADDH
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDADDH
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.STLUR.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_STLUR
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_STLUR
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrImmPost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrImmPost
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrImmPost
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrswReg.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrswReg
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrswReg
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.StrhReg.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_StrhReg
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_StrhReg
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.SWPH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_SWPH
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_SWPH
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDEORB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDEORB
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDEORB
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDAR.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_LDAR
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_LDAR
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrbImmU.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrbImmU
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrbImmU
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.SWPP.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_SWPP
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_SWPP
example : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.St1LanePost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdStructure_St1LanePost
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdStructure_St1LanePost
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDEORH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDEORH
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDEORH
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDARB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_LDARB
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_LDARB
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrhImmPost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrhImmPost
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrhImmPost
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDSET.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDSET
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDSET
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDARH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_LDARH
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_LDARH
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrhImmPre.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrhImmPre
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrhImmPre
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDSETB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDSETB
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDSETB
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDLAR.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_LDLAR
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_LDLAR
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrhImmU.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrhImmU
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrhImmU
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDSETP.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDSETP
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDSETP
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.CAS.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_CAS
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_CAS
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ldtr.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ldtr
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ldtr
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.CASB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_CASB
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_CASB
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDSMAX.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDSMAX
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDSMAX
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDLARH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_LDLARH
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_LDLARH
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrsbImmPre.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrsbImmPre
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrsbImmPre
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ldtrb.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ldtrb
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ldtrb
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDSMAXB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDSMAXB
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDSMAXB
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.STLLR.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_STLLR
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_STLLR
example : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpPair.StpPre.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdFpPair_StpPre
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdFpPair_StpPre
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrsbImmU.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrsbImmU
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrsbImmU
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDSMINH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDSMINH
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDSMINH
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.STLR_WB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_STLR_WB
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_STLR_WB
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrswImmPost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrswImmPost
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrswImmPost
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDUMAX.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDUMAX
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDUMAX
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.STLRB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_STLRB
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_STLRB
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrswImmPre.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrswImmPre
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrswImmPre
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDUMAXB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDUMAXB
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDUMAXB
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.STLRH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_STLRH
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_STLRH
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdpswPre.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdpswPre
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdpswPre
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrswImmU.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrswImmU
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrswImmU
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDUMIN.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDUMIN
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDUMIN
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.StrImmPre.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_StrImmPre
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_StrImmPre
example : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpImmediate.Stur.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdFpImmediate_Stur
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdFpImmediate_Stur
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDUMINB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDUMINB
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDUMINB
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Exclusive.STLXP.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Exclusive_STLXP
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Exclusive_STLXP
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.StrImmU.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_StrImmU
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_StrImmU
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ldur.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ldur
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ldur
example : ∀ c ∈ (IsaWitness.Std.Forms.SimdStructure.Ld1Lane.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdStructure_Ld1Lane
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdStructure_Ld1Lane
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDUMINH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDUMINH
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDUMINH
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Exclusive.STXP.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Exclusive_STXP
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Exclusive_STXP
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.StrbImmPost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_StrbImmPost
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_StrbImmPost
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ldurb.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ldurb
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ldurb
example : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpUnsigned.Ldr.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdFpUnsigned_Ldr
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdFpUnsigned_Ldr
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.StrhImmPost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_StrhImmPost
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_StrhImmPost
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ldursh.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ldursh
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ldursh
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDAPRH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_LDAPRH
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_LDAPRH
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Exclusive.LDXR.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Exclusive_LDXR
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Exclusive_LDXR
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDAPUR.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_LDAPUR
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_LDAPUR
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Exclusive.LDXRB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Exclusive_LDXRB
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Exclusive_LDXRB
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_LDAPURH
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_LDAPURH
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ld64b.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ld64b
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ld64b
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURSB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_LDAPURSB
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_LDAPURSB
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Exclusive.STLXRB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Exclusive_STLXRB
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Exclusive_STLXRB
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDADD.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDADD
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDADD
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURSH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_LDAPURSH
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_LDAPURSH
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Exclusive.STLXRH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Exclusive_STLXRH
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Exclusive_STLXRH
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDCLRH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDCLRH
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDCLRH
example : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpOrdered.Ldapur.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdFpOrdered_Ldapur
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdFpOrdered_Ldapur
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ldnp.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ldnp
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ldnp
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrbImmPost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrbImmPost
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrbImmPost
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDADDB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDADDB
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDADDB
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDAPURSW.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_LDAPURSW
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_LDAPURSW
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Exclusive.STXR.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Exclusive_STXR
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Exclusive_STXR
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDEOR.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDEOR
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDEOR
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrbImmPre.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrbImmPre
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrbImmPre
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Atomic.LDSETH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDSETH
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Atomic_LDSETH
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ordered.LDLARB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_LDLARB
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Ordered_LDLARB
example : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpPair.LdpOffset.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdFpPair_LdpOffset
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdFpPair_LdpOffset
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdrsbImmPost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrsbImmPost
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdrsbImmPost
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Exclusive.STXRH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Exclusive_STXRH
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Exclusive_STXRH
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdpPost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdpPost
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdpPost
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdpPre.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdpPre
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdpPre
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.LdpswOffset.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdpswOffset
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_LdpswOffset
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXR.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Exclusive_LDAXR
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Exclusive_LDAXR
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXRB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Exclusive_LDAXRB
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Exclusive_LDAXRB
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Exclusive.LDAXRH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Exclusive_LDAXRH
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Exclusive_LDAXRH
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Exclusive.LDXRH.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Exclusive_LDXRH
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Exclusive_LDXRH
example : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Exclusive.STXRB.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Exclusive_STXRB
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_LoadStore_Exclusive_STXRB
example : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpPair.Ldnp.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdFpPair_Ldnp
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdFpPair_Ldnp
example : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpPair.Stnp.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdFpPair_Stnp
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdFpPair_Stnp
example : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpPair.LdpPost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdFpPair_LdpPost
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdFpPair_LdpPost
example : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpPair.LdpPre.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdFpPair_LdpPre
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdFpPair_LdpPre
example : ∀ c ∈ (IsaWitness.Std.Forms.SimdFpPair.StpPost.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdFpPair_StpPost
#print axioms IsaWitness.Std.Cycle.Proof.S3CallsQ.qx_SimdFpPair_StpPost
