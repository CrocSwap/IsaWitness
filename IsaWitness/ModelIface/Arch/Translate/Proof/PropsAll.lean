/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.PropsUpd

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! # All translation properties (P1–P11), proved on the spec -/

namespace IsaWitness.Std.Translate

theorem translateProps :
    ReadSetLocal ∧ ReadsBounded ∧ UpdateIsFlags ∧ OkPermits ∧ FaultNoUpdate ∧ SingleAlt ∧
        NoLeafIsWalkFault ∧
      UpdateIdempotent ∧ OffsetKept ∧ PageUniform ∧ TagInsensitive :=
  ⟨readSetLocal, readsBounded, updateIsFlags, okPermits, faultNoUpdate, singleAlt,
      noLeafIsWalkFault,
    updateIdempotent, offsetKept, pageUniform, tagInsensitive⟩

end IsaWitness.Std.Translate
