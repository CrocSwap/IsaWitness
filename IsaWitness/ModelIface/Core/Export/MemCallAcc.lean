module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.MemCallAcc
public import IsaWitness.ModelIface.Core.P.MemCallAcc.memRead_ok_accInputs
public import IsaWitness.ModelIface.Core.P.MemCallAcc.memReadP_ok_accInputs
public import IsaWitness.ModelIface.Core.P.MemCallAcc.memSet_ok_accInputs
public import IsaWitness.ModelIface.Core.P.MemCallAcc.memSetP_ok_accInputs
public import IsaWitness.ModelIface.Core.P.MemCallAcc.setExclusive_ok_accInputs
public import IsaWitness.ModelIface.Core.P.MemCallAcc.exclusivePass_ok_accInputs
public section
/-! [X], D641: the `ModelFacts.MemCallAcc.Facts` instance, from the Core.P proofs. -/
open IsaWitness.Std.Cycle.Proof.S3CallsQ in
instance IsaWitness.ModelIface.Core.Export.memCallAccFacts :
    IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts where
  memRead_ok_accInputs := memRead_ok_accInputs
  memReadP_ok_accInputs := memReadP_ok_accInputs
  memSet_ok_accInputs := memSet_ok_accInputs
  memSetP_ok_accInputs := memSetP_ok_accInputs
  setExclusive_ok_accInputs := setExclusive_ok_accInputs
  exclusivePass_ok_accInputs := exclusivePass_ok_accInputs
#print axioms IsaWitness.ModelIface.Core.Export.memCallAccFacts
