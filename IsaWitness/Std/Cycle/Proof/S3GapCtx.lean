/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3TakenFp
public import IsaWitness.Std.Cycle.Proof.S3ReachExecInv
public import IsaWitness.Std.Cycle.Proof.S3Exact.Defs

/-! # `GapCtx`: the run context handed to the S3 part-taken gap hypotheses

Every call-level gap of `s3_partTaken_of_gaps2` is stated for an arbitrary footprint `W` and fetch state `sX`.
Its producers need the actual run:
* the S3 hypothesis and the fetch-to-execute reach (`S3Hyp`, `ReachExec`): feature and configuration facts at `sX`,
  for example `FEAT_MTE_STORE_ONLY` (Gap 6) or `SCR_EL3.GCSEn` (Gap 11);
* the shape of `W`: the form's own writes, all inside `takenLocs` (= `s3DataLocs ++ branchLocs`, ct-1's census
  bound; decision 120 option A), plus its call writes (Gap 3b).

`GapCtx W sX` packages both. `s3_partTaken_of_gaps2` builds it once, at the form's footprint `W'` (`gapCtx_of_run`),
so a `GapCtx W sX →` premise only weakens a gap: the L1 statement is unchanged. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- The run context of an S3 gap at footprint `W` and fetch state `sX`. -/
structure GapCtx (W : Footprint) (sX : IsaWitness.Std.State) : Prop where
  reach : ∃ (inv : InventoryWitnesses) (s : IsaWitness.Std.State) (c : Translate.Cfg) (acc0 : AccessDescriptor)
      (sF : IsaWitness.Std.State) (drawn : __InstrEnc × BitVec 32) (w : BitVec 32),
      S3Hyp inv s c acc0 ∧ ReachExec s sF sX drawn w
  foot : ∃ (ws : List Loc) (cs : List CallKind),
      W = execWritesFp (ws ++ callWrites cs) ∧ ∀ l ∈ ws, l ∈ takenLocs

/-- `GapCtx` at the form's footprint, from the S3 hypothesis, the reach, and the census's `Writes ⊆ takenLocs`. -/
theorem gapCtx_of_run {inv : InventoryWitnesses} {s : IsaWitness.Std.State} {c : Translate.Cfg}
    {acc0 : AccessDescriptor} {sF sX : IsaWitness.Std.State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : S3Hyp inv s c acc0) (hReach : ReachExec s sF sX drawn w) (ws : List Loc) (cs : List CallKind)
    (hWs : ∀ l ∈ ws, l ∈ takenLocs) :
    GapCtx (execWritesFp (ws ++ callWrites cs)) sX :=
  ⟨⟨inv, s, c, acc0, sF, drawn, w, H, hReach⟩, ⟨ws, cs, rfl, hWs⟩⟩

end

end IsaWitness.Std.Cycle.Proof
