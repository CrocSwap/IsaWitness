module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.MemCallAcc
public import IsaWitness.ModelIface.Core.P.MemCallAcc.memRead_ok_accInputs
public import IsaWitness.ModelIface.Core.P.MemCallAcc.memReadP_ok_accInputs
public import IsaWitness.ModelIface.Core.P.MemCallAcc.memSet_ok_accInputs
public import IsaWitness.ModelIface.Core.P.MemCallAcc.memSetP_ok_accInputs
public import IsaWitness.ModelIface.Core.P.MemCallAcc.setExclusive_ok_accInputs
public import IsaWitness.ModelIface.Core.P.MemCallAcc.exclusivePass_ok_accInputs
public import IsaWitness.ModelIface.Core.P.MemCallAcc.load64B_ok_accInputs
public import IsaWitness.ModelIface.Core.P.MemCallAcc.store64B_ok_accInputs
public import IsaWitness.ModelIface.Core.P.MemCallAcc.store64BRet_ok_accInputs
public import IsaWitness.ModelIface.Core.P.MemCallAcc.authIA_ok_accInputs
public import IsaWitness.ModelIface.Core.P.MemCallAcc.authIB_ok_accInputs
public import IsaWitness.ModelIface.Core.P.MemCallAcc.authDA_ok_accInputs
public import IsaWitness.ModelIface.Core.P.MemCallAcc.authDB_ok_accInputs
public import IsaWitness.ModelIface.Core.P.MemCallAcc.alignmentFault_ok_accInputs
public import IsaWitness.ModelIface.Core.P.MemCallAcc.abort_ok_accInputs
public import IsaWitness.ModelIface.Core.P.MemCallAcc.alignmentAbort_ok_accInputs
public section
/-! [X], D641 (+ lane-c follow-up): the `ModelFacts.MemCallAcc.Facts` instance, from the Core.P
proofs. -/
open IsaWitness.Std.Cycle.Proof.S3CallsQ in
instance IsaWitness.ModelIface.Core.Export.memCallAccFacts :
    IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts where
  memRead_ok_accInputs := memRead_ok_accInputs
  memReadP_ok_accInputs := memReadP_ok_accInputs
  memSet_ok_accInputs := memSet_ok_accInputs
  memSetP_ok_accInputs := memSetP_ok_accInputs
  setExclusive_ok_accInputs := setExclusive_ok_accInputs
  exclusivePass_ok_accInputs := exclusivePass_ok_accInputs
  load64B_ok_accInputs := load64B_ok_accInputs
  store64B_ok_accInputs := store64B_ok_accInputs
  store64BRet_ok_accInputs := store64BRet_ok_accInputs
  authIA_ok_accInputs := authIA_ok_accInputs
  authIB_ok_accInputs := authIB_ok_accInputs
  authDA_ok_accInputs := authDA_ok_accInputs
  authDB_ok_accInputs := authDB_ok_accInputs
  alignmentFault_ok_accInputs := alignmentFault_ok_accInputs
  abort_ok_accInputs := abort_ok_accInputs
  alignmentAbort_ok_accInputs := alignmentAbort_ok_accInputs
#print axioms IsaWitness.ModelIface.Core.Export.memCallAccFacts
