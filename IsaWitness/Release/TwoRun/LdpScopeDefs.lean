/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.MemReadPProof
public import IsaWitness.Release.TwoRun.LoadReady

public section
namespace IsaWitness.Release.TwoRun.LdpScope
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Release.TwoRun
set_option autoImplicit false

/-- The LDP read scope of `va` at `s`. -/
@[expose] def LdpScope (pubMem : Nat → Prop) (va : BitVec 64) (s : State) : Prop :=
  LoadReady pubMem s ∧ AccRegsOk s.regs ∧ PairAlignedInScopeAtP va 16 true s

end IsaWitness.Release.TwoRun.LdpScope
