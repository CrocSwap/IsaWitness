module
public import IsaWitness.Forms.Kit.CallArgs.Heads
public import IsaWitness.Forms.Kit.CallArgs.Walk
public import IsaWitness.Forms.Kit.CallArgs.Mem
public import IsaWitness.Forms.Kit.CallArgs.Fp

/-! The call-argument table: the raise-kind table's rows (`IsaWitness.Forms.Kit.Raises.Table`) with
each rule lemma replaced by its `Prog.CallArgs` counterpart (mkdstable.py). FP: `Effects.lower`
and `processException` (`Kit.Draws.Fp`); the `SafeRaises` delegate is not needed. -/

open IsaWitness.Forms.Impl

ca_rule SimdReg.writeV IsaWitness.Forms.Kit.CallArgs.Heads.writeV
ca_rule EodCases.eodW IsaWitness.Forms.Kit.CallArgs.Rules.eodW
ca_rule SimdAccess.checkAdvSimd IsaWitness.Forms.Kit.CallArgs.Rules.checkAdvSimd
ca_rule BtiStep.bumps IsaWitness.Forms.Kit.CallArgs.Rules.bumps
ca_rule SimdAccess.testRegs IsaWitness.Forms.Kit.CallArgs.Rules.testRegs_guard
ca_rule BtiStep.decodePrefix IsaWitness.Forms.Kit.CallArgs.Heads.decodePrefix
ca_rule SimdAccess.askFullA64 IsaWitness.Forms.Kit.CallArgs.Rules.askFullA64
ca_rule RangeTransfer.program IsaWitness.Forms.Kit.CallArgs.Rules.rangeProgram
ca_rule VectorResult.prog IsaWitness.Forms.Kit.CallArgs.Heads.vectorResultProg
ca_rule SimdAccess.checkFpen IsaWitness.Forms.Kit.CallArgs.Rules.checkFpen
ca_rule GprResult.prog IsaWitness.Forms.Kit.CallArgs.Heads.gprResultProg
ca_rule SimdAccess.askEL2 IsaWitness.Forms.Kit.CallArgs.Rules.askEL2
ca_rule SimdAccess.askHost IsaWitness.Forms.Kit.CallArgs.Rules.askHost
ca_rule VectorEnable.askEL0Mode IsaWitness.Forms.Kit.CallArgs.Rules.askEL0Mode
ca_rule VectorEnable.queryMode IsaWitness.Forms.Kit.CallArgs.Rules.queryMode
ca_rule VectorEnable.askEnabled IsaWitness.Forms.Kit.CallArgs.Rules.askEnabled
ca_rule SimdLength.lengthSetup IsaWitness.Forms.Kit.CallArgs.Rules.lengthSetup
ca_unfold SimdAccess.fpTrap
ca_rule SimdAccess.streamingTrap IsaWitness.Forms.Kit.CallArgs.Rules.streamingTrap
ca_rule SimdAccess.checkEL3 IsaWitness.Forms.Kit.CallArgs.Rules.checkEL3
ca_rule SimdAccess.checkCptr IsaWitness.Forms.Kit.CallArgs.Rules.checkCptr
ca_rule SimdAccess.checkStreaming IsaWitness.Forms.Kit.CallArgs.Rules.checkStreaming
ca_rule LdstKit.ExclStoreCU.cuStep IsaWitness.Forms.Kit.CallArgs.Rules.cuStep
ca_rule List.foldr IsaWitness.Forms.Kit.CallArgs.Rules.bumps
ca_rule Prog.thenProg IsaWitness.Forms.Kit.CallArgs.Rules.thenProg
ca_unfold Forms.VectorArithmetic.PairSpec.exec
ca_unfold Forms.VectorArithmetic.SaturatingResult.guardedExec
ca_unfold FeatureProgram.wrap
ca_unfold VectorResult.execSpec
ca_unfold LdstKit.wbOverlapLD
ca_unfold LdstKit.MemFeatureGate.lseBumpEodProg
ca_unfold LdstKit.atomicLdProg
ca_unfold LdstKit.loadProg
ca_unfold LdstKit.singleStructureNProg
ca_unfold GprResult.execSpec
ca_unfold LdstKit.wbOverlapST
ca_unfold LdstKit.setX
ca_unfold LdstKit.storeProg
ca_unfold VectorResult.sizedExecSpec
ca_unfold LdstKit.regDecode
ca_unfold LdstKit.structureProg
ca_unfold Forms.Conditional.execProg
ca_unfold Forms.LogicalShift.execProg
ca_unfold Forms.SimdStructure.multipleProg
ca_unfold LdstKit.ExclStoreCU.exclStoreCUProg
ca_unfold LdstKit.MemFeatureGate.featGuardProg
ca_unfold LdstKit.OrderedUnscaled.ldapurLoadProg
ca_unfold LdstKit.exclLoadSingleProg
ca_unfold LdstKit.loadUProg
ca_unfold LdstKit.orderedLoadProg
ca_unfold LdstKit.orderedStoreProg
ca_unfold LdstKit.pairLoadProg
ca_unfold LdstKit.pairOverlapLD
ca_unfold LdstKit.regLoadProg
ca_unfold LdstKit.signedVectorProg
ca_unfold Forms.Multiply.execProg
ca_unfold Forms.SimdFpImmediate.immediateProg
ca_unfold Forms.VectorArithmetic.IndexedMultiplyLongForms.execFor
ca_unfold BtiStep.cases
ca_unfold LdstKit.ldrVectorPairProg
ca_unfold LdstKit.pairOverlap
ca_unfold LdstKit.strVectorPairProg
ca_unfold LdstKit.structurePostProg
ca_unfold LdstKit.structurePostStoreProg
ca_unfold Memory.advanceEl0Gcs
ca_unfold Forms.AddSubCarry.drawSites
ca_unfold Forms.AddSubExtend.execProg
ca_unfold Forms.AddSubShift.execProg
ca_unfold Forms.LogicalImm.execProg
ca_unfold Forms.SimdFpPair.pairDecodeProg
ca_unfold Forms.VectorArithmetic.checked
ca_unfold LdstKit.Atomic128.atomic128Prog
ca_unfold LdstKit.Atomic128.lse128DecodeProg
ca_unfold LdstKit.OrderedUnscaled.stlurStoreProg
ca_unfold LdstKit.casSingleProg
ca_unfold LdstKit.pairStoreProg
ca_unfold LdstKit.rcpcLoadProg
ca_unfold LdstKit.regStoreProg
ca_unfold LdstKit.storeUProg
ca_unfold LdstKit.swpSingleProg
ca_unfold Forms.Bitfield.execProg
ca_unfold Forms.MoveWide.execProg
ca_unfold Forms.Reversal.Byte.execProg
ca_unfold LdstKit.ExclPair.exclStorePairCUProg
ca_unfold LdstKit.ExclPairLoad.exclLoadPairCUProg
ca_unfold LdstKit.ldpOverlap
ca_unfold LdstKit.litProg
ca_unfold LdstKit.prefetchProg
ca_unfold LdstKit.registerVectorProg
ca_unfold LdstKit.singleStructureProg
ca_unfold Forms.SimdFpOrdered.orderedProg
ca_unfold Forms.SimdFpRegister.registerProg
ca_unfold Forms.System.PacAddHint.program
ca_unfold Forms.System.PacHint.body
ca_unfold Forms.VectorArithmetic.IndexedMultiplyAccumulateForms.execFor
ca_unfold LdstKit.OrderedWB.orderedStoreWBProg
ca_unfold LdstKit.OrderedWB.rcpcLoadWBProg
ca_unfold LdstKit.ld64Prog
ca_unfold LdstKit.ldrVectorUProg
ca_unfold LdstKit.ldraProg
ca_unfold LdstKit.litPrefetchProg
ca_unfold LdstKit.pairLoadNAProg
ca_unfold LdstKit.pairStoreNAProg
ca_unfold LdstKit.rangePrefetchProg
ca_unfold LdstKit.regPrefetchProg
ca_unfold LdstKit.st64bProg
ca_unfold LdstKit.strVectorUProg
ca_unfold LdstKit.stvProg
ca_unfold LdstKit.stvoProg
ca_unfold LdstKit.vectorLiteralProg
ca_unfold SveCount.finish
ca_unfold Forms.Crypto.PMULL.exec
ca_unfold Forms.Extract.execProg
ca_unfold Forms.ScalarFP.Fabs.body
ca_unfold Forms.ScalarFP.Fccmp.body
ca_unfold Forms.ScalarFP.Fccmpe.body
ca_unfold Forms.ScalarFP.Fcmp.body
ca_unfold Forms.ScalarFP.Fcmpe.body
ca_unfold Forms.ScalarFP.Fcsel.body
ca_unfold Forms.ScalarFP.Fcvt.body
ca_unfold Forms.ScalarFP.Fcvtas.body
ca_unfold Forms.ScalarFP.FcvtasFullScalar.body
ca_unfold Forms.ScalarFP.FcvtasFullVector.body
ca_unfold Forms.ScalarFP.FcvtasHalfScalar.body
ca_unfold Forms.ScalarFP.FcvtasHalfVector.body
ca_unfold Forms.ScalarFP.Fcvtau.body
ca_unfold Forms.ScalarFP.FcvtauFullScalar.body
ca_unfold Forms.ScalarFP.FcvtauFullVector.body
ca_unfold Forms.ScalarFP.FcvtauHalfScalar.body
ca_unfold Forms.ScalarFP.FcvtauHalfVector.body
ca_unfold Forms.ScalarFP.Fcvtl.body
ca_unfold Forms.ScalarFP.Fcvtms.body
ca_unfold Forms.ScalarFP.FcvtmsFullScalar.body
ca_unfold Forms.ScalarFP.FcvtmsFullVector.body
ca_unfold Forms.ScalarFP.FcvtmsHalfScalar.body
ca_unfold Forms.ScalarFP.FcvtmsHalfVector.body
ca_unfold Forms.ScalarFP.Fcvtmu.body
ca_unfold Forms.ScalarFP.FcvtmuFullScalar.body
ca_unfold Forms.ScalarFP.FcvtmuFullVector.body
ca_unfold Forms.ScalarFP.FcvtmuHalfScalar.body
ca_unfold Forms.ScalarFP.FcvtmuHalfVector.body
ca_unfold Forms.ScalarFP.Fcvtn.body
ca_unfold Forms.ScalarFP.Fcvtns.body
ca_unfold Forms.ScalarFP.FcvtnsFullScalar.body
ca_unfold Forms.ScalarFP.FcvtnsFullVector.body
ca_unfold Forms.ScalarFP.FcvtnsHalfScalar.body
ca_unfold Forms.ScalarFP.FcvtnsHalfVector.body
ca_unfold Forms.ScalarFP.Fcvtnu.body
ca_unfold Forms.ScalarFP.FcvtnuFullScalar.body
ca_unfold Forms.ScalarFP.FcvtnuFullVector.body
ca_unfold Forms.ScalarFP.FcvtnuHalfScalar.body
ca_unfold Forms.ScalarFP.FcvtnuHalfVector.body
ca_unfold Forms.ScalarFP.Fcvtps.body
ca_unfold Forms.ScalarFP.FcvtpsFullScalar.body
ca_unfold Forms.ScalarFP.FcvtpsFullVector.body
ca_unfold Forms.ScalarFP.FcvtpsHalfScalar.body
ca_unfold Forms.ScalarFP.FcvtpsHalfVector.body
ca_unfold Forms.ScalarFP.Fcvtpu.body
ca_unfold Forms.ScalarFP.FcvtpuFullScalar.body
ca_unfold Forms.ScalarFP.FcvtpuFullVector.body
ca_unfold Forms.ScalarFP.FcvtpuHalfScalar.body
ca_unfold Forms.ScalarFP.FcvtpuHalfVector.body
ca_unfold Forms.ScalarFP.FcvtxnScalar.body
ca_unfold Forms.ScalarFP.FcvtxnVector.body
ca_unfold Forms.ScalarFP.Fcvtzs.body
ca_unfold Forms.ScalarFP.FcvtzsFullScalar.body
ca_unfold Forms.ScalarFP.FcvtzsFullVector.body
ca_unfold Forms.ScalarFP.FcvtzsHalfScalar.body
ca_unfold Forms.ScalarFP.FcvtzsHalfVector.body
ca_unfold Forms.ScalarFP.Fcvtzu.body
ca_unfold Forms.ScalarFP.FcvtzuFullScalar.body
ca_unfold Forms.ScalarFP.FcvtzuFullVector.body
ca_unfold Forms.ScalarFP.FcvtzuHalfScalar.body
ca_unfold Forms.ScalarFP.FcvtzuHalfVector.body
ca_unfold Forms.ScalarFP.Fjcvtzs.decodeSites
ca_unfold Forms.ScalarFP.Fmov.body
ca_unfold Forms.ScalarFP.FmovGen.body
ca_unfold Forms.ScalarFP.FmovImm.body
ca_unfold Forms.ScalarFP.Fneg.body
ca_unfold Forms.ScalarFP.FromIntScaled.Scvtf.body
ca_unfold Forms.ScalarFP.FromIntScaled.Ucvtf.body
ca_unfold Forms.ScalarFP.MinMax.Fmax.body
ca_unfold Forms.ScalarFP.MinMax.Fmaxnm.body
ca_unfold Forms.ScalarFP.MinMax.Fmin.body
ca_unfold Forms.ScalarFP.MinMax.Fminnm.body
ca_unfold Forms.ScalarFP.NegatedArithmetic.Fmsub.body
ca_unfold Forms.ScalarFP.NegatedArithmetic.Fnmadd.body
ca_unfold Forms.ScalarFP.NegatedArithmetic.Fnmsub.body
ca_unfold Forms.ScalarFP.NegatedArithmetic.Fnmul.body
ca_unfold Forms.ScalarFP.ScalarRoundIntegral.FrintA.body
ca_unfold Forms.ScalarFP.ScalarRoundIntegral.FrintI.body
ca_unfold Forms.ScalarFP.ScalarRoundIntegral.FrintM.body
ca_unfold Forms.ScalarFP.ScalarRoundIntegral.FrintN.body
ca_unfold Forms.ScalarFP.ScalarRoundIntegral.FrintP.body
ca_unfold Forms.ScalarFP.ScalarRoundIntegral.FrintX.body
ca_unfold Forms.ScalarFP.ScalarRoundIntegral.FrintZ.body
ca_unfold Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.body
ca_unfold Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.body
ca_unfold Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.body
ca_unfold Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.body
ca_unfold Forms.ScalarFP.Scvtf.body
ca_unfold Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.body
ca_unfold Forms.ScalarFP.SimdRoundIntegral.FrintAVector.body
ca_unfold Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.body
ca_unfold Forms.ScalarFP.SimdRoundIntegral.FrintIVector.body
ca_unfold Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.body
ca_unfold Forms.ScalarFP.SimdRoundIntegral.FrintMVector.body
ca_unfold Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.body
ca_unfold Forms.ScalarFP.SimdRoundIntegral.FrintNVector.body
ca_unfold Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.body
ca_unfold Forms.ScalarFP.SimdRoundIntegral.FrintPVector.body
ca_unfold Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.body
ca_unfold Forms.ScalarFP.SimdRoundIntegral.FrintXVector.body
ca_unfold Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.body
ca_unfold Forms.ScalarFP.SimdRoundIntegral.FrintZVector.body
ca_unfold Forms.ScalarFP.SimdRoundIntegralN.Frint32x.body
ca_unfold Forms.ScalarFP.SimdRoundIntegralN.Frint32z.body
ca_unfold Forms.ScalarFP.SimdRoundIntegralN.Frint64x.body
ca_unfold Forms.ScalarFP.SimdRoundIntegralN.Frint64z.body
ca_unfold Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.body
ca_unfold Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.body
ca_unfold Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.body
ca_unfold Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.body
ca_unfold Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.body
ca_unfold Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.body
ca_unfold Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.body
ca_unfold Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.body
ca_unfold Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.body
ca_unfold Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.body
ca_unfold Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.body
ca_unfold Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.body
ca_unfold Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.body
ca_unfold Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.body
ca_unfold Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.body
ca_unfold Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.body
ca_unfold Forms.ScalarFP.ToIntScaled.Fcvtzs.body
ca_unfold Forms.ScalarFP.ToIntScaled.Fcvtzu.body
ca_unfold Forms.ScalarFP.Ucvtf.body
ca_unfold Forms.SimdFpLiteral.program
ca_unfold Forms.SimdFpPair.Stnp.program
ca_unfold Forms.SimdFpPair.StpOffset.program
ca_unfold Forms.SimdFpPair.StpPost.program
ca_unfold Forms.SimdFpPair.StpPre.program
ca_unfold Forms.SimdFpUnsigned.Ldr.program
ca_unfold Forms.SimdFpUnsigned.Str.program
ca_unfold Forms.SimdStructure.Ld1Lane.program
ca_unfold Forms.SimdStructure.Ld1LanePost.program
ca_unfold Forms.SimdStructure.Ld1MultiplePost.program
ca_unfold Forms.SimdStructure.Ld1Replicate.program
ca_unfold Forms.SimdStructure.Ld1ReplicatePost.program
ca_unfold Forms.SimdStructure.Ld2Lane.program
ca_unfold Forms.SimdStructure.Ld2LanePost.program
ca_unfold Forms.SimdStructure.Ld2MultiplePost.program
ca_unfold Forms.SimdStructure.Ld2Replicate.program
ca_unfold Forms.SimdStructure.Ld2ReplicatePost.program
ca_unfold Forms.SimdStructure.Ld3Lane.program
ca_unfold Forms.SimdStructure.Ld3LanePost.program
ca_unfold Forms.SimdStructure.Ld3MultiplePost.program
ca_unfold Forms.SimdStructure.Ld3Replicate.program
ca_unfold Forms.SimdStructure.Ld3ReplicatePost.program
ca_unfold Forms.SimdStructure.Ld4Lane.program
ca_unfold Forms.SimdStructure.Ld4LanePost.program
ca_unfold Forms.SimdStructure.Ld4MultiplePost.program
ca_unfold Forms.SimdStructure.Ld4Replicate.program
ca_unfold Forms.SimdStructure.Ld4ReplicatePost.program
ca_unfold Forms.SimdStructure.St1Lane.program
ca_unfold Forms.SimdStructure.St1LanePost.program
ca_unfold Forms.SimdStructure.St1MultiplePost.program
ca_unfold Forms.SimdStructure.St2Lane.program
ca_unfold Forms.SimdStructure.St2LanePost.program
ca_unfold Forms.SimdStructure.St2MultiplePost.program
ca_unfold Forms.SimdStructure.St3Lane.program
ca_unfold Forms.SimdStructure.St3LanePost.program
ca_unfold Forms.SimdStructure.St3MultiplePost.program
ca_unfold Forms.SimdStructure.St4Lane.program
ca_unfold Forms.SimdStructure.St4LanePost.program
ca_unfold Forms.SimdStructure.St4MultiplePost.program
ca_unfold Forms.System.DsbBody.prog
ca_unfold Forms.System.Hvc.prog
ca_unfold Forms.System.Smc.prog
ca_unfold Forms.System.markCompatible
ca_unfold Forms.VectorArithmetic.AbsScalar.exec
ca_unfold Forms.VectorArithmetic.AbsVector.exec
ca_unfold Forms.VectorArithmetic.AddScalar.exec
ca_unfold Forms.VectorArithmetic.AddVector.exec
ca_unfold Forms.VectorArithmetic.Cls.exec
ca_unfold Forms.VectorArithmetic.Clz.exec
ca_unfold Forms.VectorArithmetic.CmeqRegScalar.exec
ca_unfold Forms.VectorArithmetic.CmeqZeroScalar.exec
ca_unfold Forms.VectorArithmetic.CmgeReg.exec
ca_unfold Forms.VectorArithmetic.CmgeRegScalar.exec
ca_unfold Forms.VectorArithmetic.CmgeZeroScalar.exec
ca_unfold Forms.VectorArithmetic.CmgtReg.exec
ca_unfold Forms.VectorArithmetic.CmgtRegScalar.exec
ca_unfold Forms.VectorArithmetic.CmgtZero.exec
ca_unfold Forms.VectorArithmetic.CmgtZeroScalar.exec
ca_unfold Forms.VectorArithmetic.CmhiScalar.exec
ca_unfold Forms.VectorArithmetic.CmhsScalar.exec
ca_unfold Forms.VectorArithmetic.CmleZero.exec
ca_unfold Forms.VectorArithmetic.CmleZeroScalar.exec
ca_unfold Forms.VectorArithmetic.CmltZeroScalar.exec
ca_unfold Forms.VectorArithmetic.Cmtst.exec
ca_unfold Forms.VectorArithmetic.CmtstScalar.exec
ca_unfold Forms.VectorArithmetic.Cnt.exec
ca_unfold Forms.VectorArithmetic.IndexedMultiplyForms.execFor
ca_unfold Forms.VectorArithmetic.NegScalar.exec
ca_unfold Forms.VectorArithmetic.NegVector.exec
ca_unfold Forms.VectorArithmetic.Rev16.exec
ca_unfold Forms.VectorArithmetic.Rev32.exec
ca_unfold Forms.VectorArithmetic.Rev64.exec
ca_unfold Forms.VectorArithmetic.Rshrn.body
ca_unfold Forms.VectorArithmetic.ShlScalar.exec
ca_unfold Forms.VectorArithmetic.SliScalar.exec
ca_unfold Forms.VectorArithmetic.SliVector.exec
ca_unfold Forms.VectorArithmetic.SqrshrnVector.body
ca_unfold Forms.VectorArithmetic.SqrshrunVector.body
ca_unfold Forms.VectorArithmetic.SqshlImmediateScalar.body
ca_unfold Forms.VectorArithmetic.SqshlImmediateVector.body
ca_unfold Forms.VectorArithmetic.SqshluImmediateScalar.body
ca_unfold Forms.VectorArithmetic.SqshluImmediateVector.body
ca_unfold Forms.VectorArithmetic.SriScalar.exec
ca_unfold Forms.VectorArithmetic.SriVector.exec
ca_unfold Forms.VectorArithmetic.SrshrScalar.exec
ca_unfold Forms.VectorArithmetic.SrshrVector.exec
ca_unfold Forms.VectorArithmetic.SrsraScalar.exec
ca_unfold Forms.VectorArithmetic.SrsraVector.exec
ca_unfold Forms.VectorArithmetic.SshrScalar.exec
ca_unfold Forms.VectorArithmetic.SshrVector.exec
ca_unfold Forms.VectorArithmetic.SsraScalar.exec
ca_unfold Forms.VectorArithmetic.SsraVector.exec
ca_unfold Forms.VectorArithmetic.SubScalar.exec
ca_unfold Forms.VectorArithmetic.SubVector.exec
ca_unfold Forms.VectorArithmetic.UqrshrnVector.body
ca_unfold Forms.VectorArithmetic.UqshlImmediateScalar.body
ca_unfold Forms.VectorArithmetic.UqshlImmediateVector.body
ca_unfold Forms.VectorArithmetic.Urecpe.exec
ca_unfold Forms.VectorArithmetic.UrshrScalar.exec
ca_unfold Forms.VectorArithmetic.UrshrVector.exec
ca_unfold Forms.VectorArithmetic.Ursqrte.exec
ca_unfold Forms.VectorArithmetic.UrsraScalar.exec
ca_unfold Forms.VectorArithmetic.UrsraVector.exec
ca_unfold Forms.VectorArithmetic.UshrScalar.exec
ca_unfold Forms.VectorArithmetic.UshrVector.exec
ca_unfold Forms.VectorArithmetic.UsraScalar.exec
ca_unfold Forms.VectorArithmetic.UsraVector.exec
ca_unfold Forms.VectorLogical.BicImm.exec
ca_unfold Forms.VectorLogical.Movi.exec
ca_unfold Forms.VectorLogical.Mvni.exec
ca_unfold Forms.VectorLogical.OrrImm.exec
ca_unfold Forms.VectorPermute.Ext.exec
ca_unfold Forms.VectorPermute.Trn1.exec
ca_unfold Forms.VectorPermute.Trn2.exec
ca_unfold Forms.VectorPermute.Uzp1.exec
ca_unfold Forms.VectorPermute.Uzp2.exec
ca_unfold Forms.VectorPermute.Zip1.exec
ca_unfold Forms.VectorPermute.Zip2.exec
ca_unfold Forms.VectorTransfer.DupGeneral.exec
ca_unfold Forms.VectorTransfer.DupScalar.exec
ca_unfold Forms.VectorTransfer.DupVector.exec
ca_unfold Forms.VectorTransfer.InsGeneral.exec
ca_unfold Forms.VectorTransfer.InsVector.exec
ca_unfold Forms.VectorTransfer.Smov.exec
ca_unfold Forms.VectorTransfer.Umov.exec
ca_rule Mem.accAcqRelProg IsaWitness.Forms.Kit.CallArgs.Mem.ca_accAcqRelProg
ca_rule Mem.accGPRProg IsaWitness.Forms.Kit.CallArgs.Mem.ca_accGPRProg
ca_rule Mem.accLDAcqPCProg IsaWitness.Forms.Kit.CallArgs.Mem.ca_accLDAcqPCProg_G
ca_unfold GuardedBtiStep.undef
ca_rule LdstKit.baseProg IsaWitness.Forms.Kit.CallArgs.Mem.ca_baseProg
ca_unfold LdstKit.ExclPair.exclStorePairProg
ca_unfold LdstKit.exclStoreSingleProg
ca_unfold LdstKit.ldraOverlap
ca_unfold LdstKit.nopProg
ca_unfold LdstKit.pairPrefix
ca_unfold LdstKit.pbaseProg
ca_unfold LdstKit.speTail
ca_unfold LdstKit.structureBaseProg
ca_unfold LdstKit.vectorImmediatePrefix
ca_unfold LdstKit.vectorMemoryBaseProg
ca_unfold LdstKit.vectorUnsignedPrefix
ca_rule Mem.accASIMDProg IsaWitness.Forms.Kit.CallArgs.Mem.ca_accASIMDProg
ca_rule Mem.accAtomicOpProg IsaWitness.Forms.Kit.CallArgs.Mem.ca_accAtomicOpProg_G
ca_unfold Mem.accDescProg
ca_rule Mem.accExLDSTProg IsaWitness.Forms.Kit.CallArgs.Mem.ca_accExLDSTProg
ca_rule Mem.accLORProg IsaWitness.Forms.Kit.CallArgs.Mem.ca_accLORProg
ca_unfold Option.elim
ca_unfold GuardedBtiStep.afterDecode
ca_unfold LdstKit.exclBaseProg
ca_unfold LdstKit.loadVector
ca_unfold LdstKit.ls64TrapProg
ca_unfold LdstKit.lsoTrapProg
ca_unfold LdstKit.lsvTrapProg
ca_rule LdstKit.spCheckProg IsaWitness.Forms.Kit.CallArgs.Mem.ca_spCheckProg
ca_unfold LdstKit.undefProg
ca_unfold LdstKit.accLS64Prog
ca_unfold LdstKit.BigEnd.bigEndProg
ca_unfold LdstKit.bigEndProg
ca_unfold LdstKit.ExclPair.exclStorePairTail
ca_rule LdstKit.loadVectorThen IsaWitness.Forms.Kit.CallArgs.Mem.ca_loadVectorThen
ca_unfold LdstKit.OrderedWB.rcpcWbTail
ca_unfold LdstKit.setBase
ca_unfold LdstKit.speExtendedTail
ca_unfold LdstKit.st64Prog
ca_unfold LdstKit.storeDataProg
ca_unfold LdstKit.storeVector
ca_unfold LdstKit.transferProg
ca_unfold LdstKit.wbTail
ca_unfold LdstKit.laneStepProg
ca_unfold LdstKit.ld64Lower
ca_unfold LdstKit.ldraBase
ca_unfold LdstKit.pairUnknown
ca_unfold LdstKit.replicateStepProg
ca_unfold LdstKit.setPair
ca_unfold LdstKit.setSP
ca_unfold LdstKit.speSetDataVATail
ca_unfold LdstKit.st64Lower
ca_rule LdstKit.storeVectorThen IsaWitness.Forms.Kit.CallArgs.Mem.ca_storeVectorThen
ca_unfold LdstKit.vectorPairExit
ca_unfold RangeTransfer.programFrom
ca_unfold LdstKit.spCheckIf
ca_unfold LdstKit.speSIMDFPTail
ca_unfold LdstKit.statusProg
ca_unfold LdstKit.writeVectorPair
ca_unfold LdstKit.elementProg
ca_unfold LdstKit.structureExitProg
ca_unfold LdstKit.postProg
ca_unfold LdstKit.writeBaseProg
ca_unfold SveAccess.checkVectorMode
ca_unfold SveAccess.checkVectorEL2
ca_unfold SveAccess.vectorTrap
ca_unfold SveAccess.smeTrap
ca_unfold SveAccess.routeTrap
ca_unfold SveAccess.enterTrap
ca_unfold SveAccess.sveTrap
ca_unfold SveAccess.checkVectorEL3

ca_rule Forms.ScalarFP.Effects.lower IsaWitness.Forms.Kit.CallArgs.Fp.lower
ca_rule Forms.ScalarFP.processException IsaWitness.Forms.Kit.CallArgs.Fp.processException
