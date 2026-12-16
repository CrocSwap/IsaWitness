/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.S3.Hyp

@[expose] public noncomputable section

/-! # Cycle.S3.Conditions: named S3 configuration conditions (Doug via boss 13:20Z; add-only)

S3 keeps these configuration conditions as assumptions: the S3 hypotheses (`S3HypG`, and the L2
`S3RunHypsV2`) carry them as fields, and the S3/L2 statements do not derive them. Each one is
named here with its claim-condition tag, so a claim built on S3 lists it. Nothing changes in any
statement: each name abbreviates the predicate of the existing field. -/

set_option autoImplicit false

namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Regime

/-- CLAIM CONDITION `CC-S3-EL3` (S3 configuration condition, kept as an assumption by Doug's
decision; the `nonSecure` field of `S3HypG`/`S3RunHypsV2`, signed by Doug with the same scope as
S5): the cycle runs non-secure with EL3 implemented, i.e. FEAT_RME is not implemented, EL3 is
implemented, and `SCR_EL3.NS = 1`. The model reads the effective security state, and
`CurrentSecurityState = NonSecure` also holds on a chip without EL3, so this does not follow from
the fetch translation (`tr`). A deployment meets it when the firmware runs the OS in the non-secure
world on a chip without RME. If a chip implements FEAT_RME, this condition is false there, so every
S3-based claim is vacuous for that chip.

GB10: TO BE CONFIRMED (ledger evidence item `CC-S3-EL3`). That GB10 lacks RME is not yet
established. Current evidence: (a) the generated chip data `Chip.GB10.implementedX925` /
`implementedA725` record `FEAT_RME = some false` (generator input not cited here); (b) the ledger's
`ID_AA64PFR0_EL1 = 0x0001000100110011` (docs/memmodel/GB10-C2-LEDGER.md) has RME [55:52] = 0, but
this is the value Linux exposes to EL0, and Linux hides the RME field there, so (b) is not
conclusive. Confirmation needs an EL1/EL3 read of `ID_AA64PFR0_EL1.RME` on the device or the
X925/A725 TRM statement. EL3 implemented and `SCR_EL3.NS = 1` (Linux non-secure) are firmware
facts on the same evidence item. -/
abbrev S3NonSecureEL3 (r : Regs) : Prop := UserView.NonSecureCycle r

/-- `CC-S3-EL3` unfolded. -/
theorem s3NonSecureEL3_def (r : Regs) :
    S3NonSecureEL3 r = (featureAt r .FEAT_RME = false ∧ haveEL r EL3 = true ∧
      _get_SCR_EL3_Type_NS (Register.SCR_EL3.get r) = 1#1) :=
  rfl

/-- The S3 claim conditions: a tag and the named predicate it refers to. A claim that uses S3
lists each entry as a condition of the claim. -/
def s3ClaimConditions : List (String × String) :=
  [("CC-S3-EL3",
    "IsaWitness.Std.Cycle.Proof.S3NonSecureEL3 " ++
    "(¬FEAT_RME ∧ EL3 implemented ∧ SCR_EL3.NS = 1); " ++
    "GB10 evidence: TO BE CONFIRMED (chip data FEAT_RME = some false; " ++
    "EL0 ID_AA64PFR0_EL1.RME = 0 " ++
    "is Linux-sanitized, not conclusive; needs EL1/EL3 ID_AA64PFR0_EL1.RME read or X925/A725 TRM)")]

end IsaWitness.Std.Cycle.Proof
