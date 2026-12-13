/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Chip.Interface.Profile
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public section

/-! Signed text (vocabulary.lean.txt,
    section IsaWitness.Chip.Discharge); body verbatim (D593). Re-rooted per NAMEMAP (D591/D592). -/

namespace IsaWitness.Chip
open IsaWitness.ModelIface.Model
open IsaWitness.Std (State Form featureAt UserReady Atom Ctx
  ValidImplementedVectorLength maximumNonStreamingVectorLength ImplementationParametersWellFormed
  SecurityEncodingValid CensusReady)

/-- Register file `r` agrees with `c`'s decided microarchitectural vector-length IMPDEF parameters.
    -/
def CoreMatchesImpdef (c : CoreProfile) (r : Regs) : Prop :=
  (∀ n, c.microarchitecture.maxSveVectorBits = some n → Register.__max_implemented_sveveclen.get r
      = Int.ofNat n) ∧
  (∀ n, c.microarchitecture.maxSmeVectorBits = some n → Register.__max_implemented_smeveclen.get r
      = Int.ofNat n)

/-- Full chip match: some core `i` of `chip` matches `r` on ID registers, decided features, and
    decided IMPDEF vector-length parameters. -/
def MatchesChipFull (chip : ChipProfile) (r : Regs) : Prop :=
  ∃ i, CoreMatches (chip.core i) r ∧ CoreMatchesImpdef (chip.core i) r


end IsaWitness.Chip
