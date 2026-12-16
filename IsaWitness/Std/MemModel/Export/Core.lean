/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Litmus
public import IsaWitness.Std.MemModel.Runner
public import IsaWitness.Std.MemModel.Theorems
public import IsaWitness.Std.MemModel.Interface.Thread
public import IsaWitness.Std.MemModel.SinglePE
public import IsaWitness.Std.MemModel.DRFSC
public import IsaWitness.Std.MemModel.DRFSCWitness
public import IsaWitness.Std.MemModel.Conformance

/-!
# Public Export Root for `IsaWitness.Std.MemModel` (D1589 AX-model)

Re-exports the EL0 `aarch64.cat` specification (`Rel`, `Variant`, `Exec`,
`Cat.{Deps,HwReqs,AArch64}`), the verified Boolean checker (`Check`), kernel
litmus proofs (`Litmus`), executable differential runner (`Runner`), and L1
coherence meta-theorems (`Theorems`).
-/
