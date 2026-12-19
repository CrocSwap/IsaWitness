/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Cache.DcZeroDescriptor
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.Arch.Interface.Translate.Spec

@[expose] public noncomputable section

/-! # User Lane L3B (`M7 DcZvaV3`): `DcZeroScopeKit` — `DcZeroDesc` & `DcMapped` scope lemmas -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.User.Cache
set_option autoImplicit false

/-- Extract the core DCZero access-type and EL0 properties cleanly. -/
theorem dcZeroDescProps_core {acc : AccessDescriptor} (h : DcZeroDescProps acc) :
    acc.acctype = .AccessType_DCZero ∧ acc.el = EL0 :=
  ⟨h.acctype, h.el0⟩

/-- A mapped DCZero leaf has a non-empty physical target address. -/
theorem dcZero_mapped_exists {c : Cfg} {m : PhysMem} {va : BitVec 64} {pa : Nat}
    {u : Option LeafUpdate}
    (h : okResult (translate c m ⟨false, true, false, true⟩ va) = some (pa, u)) :
    ∃ p, okResult (translate c m ⟨false, true, false, true⟩ va) = some (p, u) :=
  ⟨pa, h⟩

end IsaWitness.Cycle.Proof.User.Cache
