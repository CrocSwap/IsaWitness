/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0

/-! The register argument of each access descriptor must support non-secure loads. -/

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store
set_option autoImplicit false

/-- Registers `r` produce a non-secure, non-transactional EL0 load `AccessDescriptor`
(the exact `r`-dependencies of `InScope` through `Mem.accGPR0`). -/
@[expose] def AccRegsOk (r : Regs) : Prop :=
  security0 r = .SS_NonSecure ∧ tmeFlag r = false

/-- Non-vacuous `r`-restricted aligned in-scope domain predicate (replaces vacuous
`AlignedInScopeAt`). -/
@[expose] def AlignedInScopeAtP (va : BitVec 64) (n : Nat) (tag : Bool) (s : State) : Prop :=
  isAligned va n = true ∧
  ∀ (D : AccessDescriptor) (r : Regs), AccRegsOk r →
    let acc := Mem.accGPR0 .MemOp_LOAD false false tag D r
    ∃ c, InScope s va acc c ∧
      ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p →
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          (∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome)

/-- Non-vacuous `r`-restricted pair-aligned in-scope domain predicate (replaces vacuous
`PairAlignedInScopeAt`). -/
@[expose] def PairAlignedInScopeAtP (va : BitVec 64) (n : Nat) (tag : Bool) (s : State) : Prop :=
  isAligned va (n / 2) = true ∧
  ∀ (D : AccessDescriptor) (r : Regs), AccRegsOk r →
    let acc := Mem.accGPR0 .MemOp_LOAD false false tag D r
    (inQuantity16 va n →
      ∃ c, InScope s va acc c ∧
        ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
          ∀ pa a g p, alt.outcome = .ok pa a g p →
            (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
            (∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome)) ∧
    (¬inQuantity16 va n →
      ∃ c₁ c₂, InScope s va acc c₁ ∧
        (∀ alt ∈ (translate c₁ (memOf s) (accessOf acc true) va).alts,
          ∀ pa a g p, alt.outcome = .ok pa a g p →
            (∀ i < n / 2, isMMIO (pa + i) = false) ∧ pa + n / 2 ≤ 2 ^ 56 ∧
            (∀ i < n / 2, ((applyUpdate c₁.ee s.mem alt.update).get? (pa + i)).isSome)) ∧
        ∀ alt₁ ∈ (translate c₁ (memOf s) (accessOf acc true) va).alts,
          let va₂ := Sail.BitVec.addInt va (n / 2 : Nat)
          let s' : State := { s with mem := applyUpdate c₁.ee s.mem alt₁.update }
          InScope s' va₂ acc c₂ ∧
            ∀ alt₂ ∈ (translate c₂ (memOf s') (accessOf acc true) va₂).alts,
              ∀ pa a g p, alt₂.outcome = .ok pa a g p →
                (∀ i < n / 2, isMMIO (pa + i) = false) ∧ pa + n / 2 ≤ 2 ^ 56 ∧
                (∀ i < n / 2, ((applyUpdate c₂.ee s'.mem alt₂.update).get? (pa + i)).isSome))

end IsaWitness.Release.TwoRun
