/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.Export.SveV1.R
public import IsaWitness.Cycle.Export.SveV1.R
public import IsaWitness.ModelIface.Decode.Interface.NonInventory
public import IsaWitness.ModelIface.Core.Interface.Model

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1
open IsaWitness.Std.Cycle IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Decode.SveV1
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

/-- Index in the unmodified outside-inventory list, distinct from the global SEE number. -/
def sourcePosition : DeltaKey → Nat
  | .whilelo => 835
  | .cntb => 925
  | .dup => 1019
  | .ptrue => 1034
  | .ld1bBr => 1477
  | .ld1bBi => 1538
  | .st1bBr => 1673
  | .st1bBi => 1726

def sourceRoot (k : DeltaKey) : NonInvRoot :=
  ⟨k.desc.root, k.desc.mask, k.desc.value, k.desc.see, none, [], some [.FEAT_SVE, .FEAT_SME]⟩

theorem sourceAt (k : DeltaKey) :
    nonInventoryRoots[sourcePosition k]? = some (sourceRoot k) := by
  cases k <;> rfl

theorem sourceEnabled {w : BitVec 32} {k : DeltaKey} {r : Regs}
    (h : select w none = some (.extra k))
    (guard : featureAt r .FEAT_SVE = true ∨ featureAt r .FEAT_SME = true) :
    OutsideInventoryEnabled r w = true := by
  refine List.any_eq_true.mpr ⟨sourceRoot k, List.mem_of_getElem? (sourceAt k), ?_⟩
  simp [NonInvRoot.matches, NonInvRoot.enabled, sourceRoot, entryIff.mp h, guard]

/-- The complete Sail result (success or error) for any source hit. No supplied dispatcher,
program, chip, inventory or feature hypothesis. Even feature-disabled handlers are executed. -/
theorem execute (real : Type) [SailReal real] (pc : Int) (s : State) (w : BitVec 32)
    (k : DeltaKey) (hit : w &&& k.desc.mask = k.desc.value)
    (below : Register.SEE.get s.regs < k.desc.see) :
    select w (some (Register.SEE.get s.regs)) = some (.extra k) ∧
      (__DecodeA64 (real := real) pc w : SailM Unit) s =
        handler w k { s with regs := Register.SEE.set k.desc.see s.regs } :=
  ⟨selectIff.mpr ⟨hit, below⟩, (routes k w hit).dispatch real pc s (decide_eq_true below)⟩

theorem selectedRun (real : Type) [SailReal real] (pc : Int) (s : State)
    {w : BitVec 32} {k : DeltaKey}
    (h : select w (some (Register.SEE.get s.regs)) = some (.extra k)) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s =
      handler w k { s with regs := Register.SEE.set k.desc.see s.regs } :=
  (execute real pc s w k (selectIff.mp h).1 (selectIff.mp h).2).2

end IsaWitness.Std.SveV1
