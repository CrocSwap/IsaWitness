/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Features.Defs

open Sail ArmFull ArmFull.Functions
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
@[expose] public section

/-- Extra ordering alternative only for SIMD release, neither exclusive nor acquire.
The common store checks below still apply. -/
def SimdRelease (a : AccessDescriptor) : Prop :=
  a.acctype = .AccessType_ASIMD ∧ a.relsc = true ∧ a.acqsc = false ∧
  a.acqpc = false ∧ a.exclusive = false ∧ a.limitedordered = false ∧ a.nontemporal = false

/-- Common tail of the proposed single-write clauses. The pair-write clause stays unchanged. -/
def WriteFlagsV2 (a : AccessDescriptor) : Prop :=
  a.nonfault = false ∧ a.firstfault = false ∧ a.ls64 = false ∧ a.tagaccess = false ∧ a.a32lsmd = false ∧
  a.write = true ∧ a.read = false ∧ a.atomicop = false ∧ a.rcw = false ∧
  (a.exclusive = true → a.acctype = .AccessType_GPR) ∧
  ((a.acqsc || a.acqpc || a.relsc) = true → a.acctype = .AccessType_GPR ∨ SimdRelease a)

/-- Instantiate with the call state's current EL, security0 and tmeFlag. -/
def WriteArgsV2 (el : BitVec 2) (ss : SecurityState) (tx : Bool) (n : Nat) (a : AccessDescriptor) : Prop :=
  (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
  (a.el = el ∨ a.el = EL0) ∧ (a.ss = ss ∨ a.ss = .SS_NonSecure) ∧
  (a.acctype = .AccessType_GPR ∨ a.acctype = .AccessType_ASIMD) ∧
  (a.transactional = tx ∨ a.transactional = false) ∧ WriteFlagsV2 a

/-- Corresponding Gap 5 clause after fixing the descriptor inputs. -/
def WriteQV2 (n : Nat) (a : AccessDescriptor) : Prop :=
  (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
  a.el = EL0 ∧ a.ss = .SS_NonSecure ∧
  (a.acctype = .AccessType_GPR ∨ a.acctype = .AccessType_ASIMD) ∧
  a.transactional = false ∧ WriteFlagsV2 a

end
end IsaWitness.Std.Cycle.Proof
