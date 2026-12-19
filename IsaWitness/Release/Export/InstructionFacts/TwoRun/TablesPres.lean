/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.TablesPres
public import IsaWitness.ModelIface.Step.Export.UserMappedPage

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun
open ArmFull IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
set_option autoImplicit false

export _root_.IsaWitness.Release.TwoRun
  (applyUpdate_get?_agree applyUpdate_memOf_hit descAddr_mod8)

theorem updatePublic : ∃ (_ : Bool) (m n : Std.ExtHashMap Nat (BitVec 8)) (pub : Nat → Prop),
    (∀ a, pub a → m.get? a = n.get? a) ∧ ∃ (_ : Option LeafUpdate) (a : Nat), pub a :=
  ⟨false, start.mem, start.mem, (· = 0x3000), fun _ _ => rfl,
    some ⟨0x3000, 0x20743, 0x207c3⟩, 0x3000, rfl⟩

theorem updateByte : ∃ (_ : Bool) (_ : State) (_ : LeafUpdate) (j : Nat), j < 8 :=
  ⟨false, start, ⟨0x3000, 0x20743, 0x207c3⟩, 3, by decide⟩

theorem tableAlignment : ∃ (_ : Cfg) (_ : Nat) (base : Nat) (_ : BitVec 64), base % 8 = 0 :=
  ⟨config, 3, 0x3000, 0, rfl⟩

export _root_.IsaWitness.Release.TwoRun (nextTable_mod8)
export _root_.IsaWitness.Release.TwoRun (tableBase0_mod8)

export _root_.IsaWitness.Release.TwoRun (applyUpdate_memOf_ne cfgAt_with_mem)

theorem outsideUpdate : ∃ (_ : Bool) (_ : State) (u : LeafUpdate) (pa : Nat),
    ∀ i < 8, u.addr + i ≠ pa := by
  refine ⟨false, start, ⟨0x3000, 0x20743, 0x207c3⟩, 0x20000, ?_⟩
  change ∀ i < 8, 0x3000 + i ≠ (0x20000 : Nat)
  omega

end IsaWitness.Release.Export.InstructionFacts.TwoRun
