module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.SailRealPow
public import IsaWitness.ModelIface.Core.P.SailRealPow
public section
/-! [X] (ct-1 C9): the `ModelFacts.SailRealPow.Facts` instance. -/
instance IsaWitness.ModelIface.Core.Export.sailRealPowFacts :
    IsaWitness.ModelIface.ModelFacts.SailRealPow.Facts where
  npow_eq_spec := IsaWitness.ModelIface.Core.P.SailRealPow.npow_eq_spec
