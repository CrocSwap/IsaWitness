/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogicalNot
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogicalImm
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermuteExt
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareReg
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareZero
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithMaxDiff
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithHalving
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithDisparate
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftRightScalar
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftRightVector
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithRev
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithCount
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduce
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithResize
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduceMax
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithRbitAddp
public import IsaWitness.ModelIface.Decode.FormsStep.VectorTransferDupIns
public import IsaWitness.ModelIface.Decode.FormsStep.VectorTransferSmov
public import IsaWitness.ModelIface.Decode.FormsStep.VectorTransferUmovTbl

/-!
# `IsaWitness.ModelIface.Decode.Export.FormsStepSimd` (D934 / D937 / D969)

Exports `FormData.Step` equations for the SIMD/FP half of `Forms.Open.step` (`ct-1`).
Current coverage (131/279):
- `VectorLogical` (13/15): `And`, `BicReg`, `Orn`, `OrrReg`, `Bif`, `Bit`, `Bsl`, `Eor`, `Not`,
  `BicImm`, `OrrImm`, `Mvni`, `Movi`.
- `VectorPermute` (7/7): `Ext`, `Trn1`, `Trn2`, `Uzp1`, `Uzp2`, `Zip1`, `Zip2`.
- `VectorTransfer` (9/9): `DupScalar`, `DupVector`, `DupGeneral`, `InsVector`, `InsGeneral`,
  `Smov`, `Umov`, `Tbl`, `Tbx`.
- `VectorArithmetic` (102/227):
  - Wrapping unary/binary (8), register compare (12), zero compare (10), extrema/abs-diff (12),
    halving & pairwise add (7), disparate widening (12), immediate right shifts scalar+vector (16),
    rev16/32/64 (3), cls/clz/cnt (3), saddlv/uaddlv/saddlp/uaddlp/sadalp/uadalp (6),
    shll/xtn/addhn/raddhn/subhn/rsubhn (6), smaxv/sminv/umaxv/uminv (4), rbit/addpScalar/addv (3).
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace IsaWitness.Export.FormsStepSimd

export IsaWitness.ModelIface.Decode.FormsStep.VectorLogical (
  step_and step_bicReg step_orn step_orrReg
  step_bif step_bit step_bsl step_eor)

export IsaWitness.ModelIface.Decode.FormsStep.VectorLogicalNot (step_not)

export IsaWitness.ModelIface.Decode.FormsStep.VectorLogicalImm (
  step_bicImm step_orrImm step_mvni step_movi)

export IsaWitness.ModelIface.Decode.FormsStep.VectorPermuteExt (step_ext)

export IsaWitness.ModelIface.Decode.FormsStep.VectorPermute (
  step_trn1 step_trn2 step_uzp1 step_uzp2 step_zip1 step_zip2)

export IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap (
  step_absScalar step_absVector step_negScalar step_negVector
  step_addScalar step_addVector step_subScalar step_subVector)

export IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareReg (
  step_cmeqRegScalar step_cmeqRegVector step_cmtstScalar step_cmtstVector
  step_cmgeRegScalar step_cmgeRegVector step_cmgtRegScalar step_cmgtRegVector
  step_cmhiScalar step_cmhiVector step_cmhsScalar step_cmhsVector)

export IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareZero (
  step_cmeqZeroScalar step_cmeqZeroVector step_cmgeZeroScalar step_cmgeZeroVector
  step_cmgtZeroScalar step_cmgtZeroVector step_cmleZeroScalar step_cmleZeroVector
  step_cmltZeroScalar step_cmltZeroVector)

export IsaWitness.ModelIface.Decode.FormsStep.VectorArithMaxDiff (
  step_smaxVector step_sminVector step_umaxVector step_uminVector
  step_smaxp step_sminp step_umaxp step_uminp
  step_sabaVector step_sabdVector step_uabaVector step_uabdVector)

export IsaWitness.ModelIface.Decode.FormsStep.VectorArithHalving (
  step_shaddVector step_uhaddVector step_shsubVector step_uhsubVector
  step_srhaddVector step_urhaddVector step_addpVector)

export IsaWitness.ModelIface.Decode.FormsStep.VectorArithDisparate (
  step_sabalVector step_sabdlVector step_uabalVector step_uabdlVector
  step_saddl step_ssubl step_uaddl step_usubl
  step_saddw step_ssubw step_uaddw step_usubw)

export IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftRightScalar (
  step_srshrScalar step_srsraScalar step_sshrScalar step_ssraScalar
  step_urshrScalar step_ursraScalar step_ushrScalar step_usraScalar)

export IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftRightVector (
  step_srshrVector step_srsraVector step_sshrVector step_ssraVector
  step_urshrVector step_ursraVector step_ushrVector step_usraVector)

export IsaWitness.ModelIface.Decode.FormsStep.VectorArithRev (
  step_rev16 step_rev32 step_rev64)

export IsaWitness.ModelIface.Decode.FormsStep.VectorArithCount (
  step_cls step_clz step_cnt)

export IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduce (
  step_saddlv step_uaddlv step_saddlp step_uaddlp step_sadalp step_uadalp)

export IsaWitness.ModelIface.Decode.FormsStep.VectorArithResize (
  step_shll step_xtn step_addhn step_raddhn step_subhn step_rsubhn)

export IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduceMax (
  step_smaxv step_sminv step_umaxv step_uminv)

export IsaWitness.ModelIface.Decode.FormsStep.VectorArithRbitAddp (
  step_rbit step_addp_scalar step_addv)

export IsaWitness.ModelIface.Decode.FormsStep.VectorTransferDupIns.DupScalar (step_dup_scalar)
export IsaWitness.ModelIface.Decode.FormsStep.VectorTransferDupIns.DupVector (step_dup_vector)
export IsaWitness.ModelIface.Decode.FormsStep.VectorTransferDupIns.DupGeneral (step_dup_general)
export IsaWitness.ModelIface.Decode.FormsStep.VectorTransferDupIns.InsVector (step_ins_vector)
export IsaWitness.ModelIface.Decode.FormsStep.VectorTransferDupIns.InsGeneral (step_ins_general)
export IsaWitness.ModelIface.Decode.FormsStep.VectorTransferSmov.Smov (step_smov)
export IsaWitness.ModelIface.Decode.FormsStep.VectorTransferUmovTbl.Umov (step_umov)
export IsaWitness.ModelIface.Decode.FormsStep.VectorTransferUmovTbl.Tbl (step_tbl)
export IsaWitness.ModelIface.Decode.FormsStep.VectorTransferUmovTbl.Tbx (step_tbx)

end IsaWitness.Export.FormsStepSimd
