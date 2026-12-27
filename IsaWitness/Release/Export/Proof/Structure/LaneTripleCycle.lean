/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Structure.LaneTripleStart
public import IsaWitness.Cycle.Export.UserSimdStructL5A
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Lanes.StructureEntryCore
public import IsaWitness.Cycle.Interface.UserSimdStruct
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Cycle.Export.UserSimdStructL5AP6
public import IsaWitness.Cycle.Interface.StateFacts

@[expose] public noncomputable section

/-! # User Lane L5D (`M3` A40): `LaneTripleCycle` — D393 LD3 EC=0x24 outcome & `ld3Count` lower bound

Combines `LaneTripleImage` + `LaneTripleStart` + `L5A`:
- Universal EC=0x24 bound (`LaneTripleOutcome s t ∧ LaneAgree [0, 1] (projRegs s) (projRegs t)`)
  for any execution fetching `tripleWord`.
- Tightness / refutation witnesses: when `V0` and `V1` low 64-bit lanes are overwritten with `0#64`
  on the `PC=0, X1=0xff0` LD3 image, `lo0 ≠ 0 ∨ lo1 ≠ 0` refutes `EntryOffsetFP` (forcing
  `StructureEntry`), and `lo1 ≠ 0` refutes `LaneAgree [0]` (strictly wider than LD2).
- `ld3Count` `2^128`-element fiber injection: `BitVec 64 × BitVec 64 ↪ UserRegs` of distinct start
  projections all agreeing with the single zero-overwritten end state outside `[0, 1]`.
-/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Std.Exception.SvcDecode
open IsaWitness.Cycle.Proof.User.Lanes

open IsaWitness.Cycle.Proof.User
open IsaWitness.Cycle.Proof.User.Structure
namespace IsaWitness.Release.Export.Proof.Structure
set_option autoImplicit false

private theorem append_lo64_ne {hi a b : BitVec 64} (hne : a ≠ b) :
    (hi +++ a : BitVec 128) ≠ hi +++ b := by
  intro heq
  apply hne
  ext i hlt
  have e := congrArg (fun x : BitVec (64 + 64) => x.getLsbD i) heq
  simp only [BitVec.getLsbD_append, hlt, ↓reduceIte] at e
  exact e

/-- Overwriting `V0` and `V1` low 64-bit lanes with `0#64` at an EC=0x24 abort refutes
`EntryOffsetFP` whenever `lo0 ≠ 0#64 ∨ lo1 ≠ 0#64`. -/
theorem laneTriple_refutes_entryOffsetFP {base t : State} {hi0 hi1 lo0 lo1 : BitVec 64}
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24)
    (ht0 : (projRegs t).vlow 0 = hi0 +++ 0#64)
    (ht1 : (projRegs t).vlow 1 = hi1 +++ 0#64)
    (hne : lo0 ≠ 0#64 ∨ lo1 ≠ 0#64) :
    ¬ EntryOffsetFP (tripleStartLo64 base hi0 hi1 lo0 lo1) t := by
  rcases hne with h0 | h1
  · apply not_entryOffsetFP_of_vlow_ne (i := 0) ec
    rw [ht0, tripleStartLo64, tripleStart_vlow0]
    exact (append_lo64_ne h0).symm
  · apply not_entryOffsetFP_of_vlow_ne (i := 1) ec
    rw [ht1, tripleStartLo64, tripleStart_vlow1]
    exact (append_lo64_ne h1).symm

/-- Overwriting `V1` low 64-bit lane with `0#64` refutes `LaneAgree [0]` whenever `lo1 ≠ 0#64`,
showing LD3 strictly exceeds the single-register LD2 bound `[0]`. -/
theorem laneTriple_refutes_laneAgree0 {base t : State} {hi0 hi1 lo0 lo1 : BitVec 64}
    (ht1 : (projRegs t).vlow 1 = hi1 +++ 0#64) (h1 : lo1 ≠ 0#64) :
    ¬ LaneAgree [0] (projRegs (tripleStartLo64 base hi0 hi1 lo0 lo1)) (projRegs t) := by
  intro hag
  have eq1 := hag.2 1 (by decide)
  rw [ht1, tripleStartLo64, tripleStart_vlow1] at eq1
  exact append_lo64_ne h1 eq1

/-- **D393 `ld3Count` `2^128`-fiber lower bound**: for any end state `t` agreeing with `base`
outside `[0, 1]`, there is an injective map `BitVec 64 × BitVec 64 ↪ UserRegs` of `2^128`
distinct LD3 start projections all satisfying `LaneAgree [0, 1]` with `projRegs t`. -/
theorem laneTriple_ld3Count_fiber {base t : State} (hi0 hi1 : BitVec 64)
    (hbase : LaneAgree [0, 1] (projRegs base) (projRegs t)) :
    ∃ f : BitVec 64 × BitVec 64 → UserRegs,
      Function.Injective f ∧ ∀ p, LaneAgree [0, 1] (f p) (projRegs t) := by
  refine ⟨fun p => projRegs (tripleStartLo64 base hi0 hi1 p.1 p.2),
    tripleStartLo64_projRegs_inj base hi0 hi1, ?_⟩
  intro ⟨lo0, lo1⟩
  refine ⟨?_, ?_⟩
  · exact hbase.1
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    dsimp only [tripleStartLo64]
    rw [tripleStart_vlow_other base (hi0 +++ lo0) (hi1 +++ lo1) hj.1 hj.2]
    exact hbase.2 j (by simp [hj.1, hj.2])

end IsaWitness.Release.Export.Proof.Structure
