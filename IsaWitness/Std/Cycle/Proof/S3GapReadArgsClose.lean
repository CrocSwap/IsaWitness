/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3GapReadArgs
public import IsaWitness.Std.Cycle.Proof.S3GapCtx
public import IsaWitness.Std.Cycle.Proof.S3TakenQ
public import IsaWitness.Std.Cycle.Proof.S3ReadyExec
import all IsaWitness.Std.Cycle.Proof.S3TakenQ

/-! # Gap 4 closer (`memReadArgs`) at `PartTakenQ`

`memReadArgs` of `s3_partTaken_final` from the gap context, the same shape as Gap 5's `memWriteArgs_of_gapCtx`:
* `ReadQ` / `ReadPQ` are `PartTakenQ`'s `.read` / `.readP` clauses (`readQ_of`, `readPQ_of`);
* `MemPremises sX` comes from `S3HypBase.memCfg` along the prefix (`memPremises_reachExec`);
* two per-call residuals stay hypotheses: `hNS` / `hNSP` (`NoVaRangeStraddle`, the decision 111 card row, as for
  Gap 5) and `hOff` (`¬ OrderedOffHalvesP`, the decision 113 P4c named exclusion, decision 121).

Satisfiability: the core lemmas' `S3GapReadArgsSat.gb10_memReadArgs_sat` / `gb10_memReadPArgs_sat` (GB10's mapped
witness) until the shared `gapCtx_sat` lands. -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- `PartTakenQ`'s `.read` clause is `ReadQ`. -/
theorem readQ_of {u : IsaWitness.Std.State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    (hQ : PartTakenQ u (.mem (.read va n acc))) : ReadQ u n acc := by
  unfold PartTakenQ at hQ
  exact hQ

/-- `PartTakenQ`'s `.readP` clause gives `ReadPQ` (it adds `GPR → unordered`). -/
theorem readPQ_of {u : IsaWitness.Std.State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair : Bool}
    (hQ : PartTakenQ u (.mem (.readP va n acc pair))) : ReadPQ u n acc pair := by
  unfold PartTakenQ at hQ
  obtain ⟨h1, h2, h3, -, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hQ
  exact ⟨h1, h2, h3, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- **Gap 4 closer (`memReadArgs`)**: both halves of `memReadArgs` at `PartTakenQ` from the gap context, under the
per-call residuals `NoVaRangeStraddle` (decision 111) and `¬ OrderedOffHalvesP` (P4c, decision 121). -/
theorem memReadArgs_of_gapCtx {W : Footprint} {sX u : IsaWitness.Std.State} (hC : GapCtx W sX)
    (hB : DataMemoryBacked sX) (hI : ExecInvW W sX u)
    (hNS : ∀ va n acc, PartTakenQ u (.mem (.read va n acc)) → NoVaRangeStraddle va n)
    (hNSP : ∀ va n acc pair, PartTakenQ u (.mem (.readP va n acc pair)) → NoVaRangeStraddle va n)
    (hOff : ∀ va n acc pair, PartTakenQ u (.mem (.readP va n acc pair)) → ¬ OrderedOffHalvesP va n acc pair) :
    (∀ va n acc, PartTakenQ u (.mem (.read va n acc)) → MemReadPremise u va n acc) ∧
    (∀ va n acc pair, PartTakenQ u (.mem (.readP va n acc pair)) → MemReadPPremise u va n acc pair) := by
  obtain ⟨_, _, _, _, _, _, _, H, hReach⟩ := hC.reach
  have hM := memPremises_reachExec H hReach H.memCfg
  exact ⟨fun va n acc hQ => memReadPremise_of_readQ hB hM hI (readQ_of hQ) (hNS va n acc hQ),
    fun va n acc pair hQ =>
      memReadPPremise_of_readPQ hB hM hI (readPQ_of hQ) (hNSP va n acc pair hQ) (hOff va n acc pair hQ)⟩

end

end IsaWitness.Std.Cycle.Proof
