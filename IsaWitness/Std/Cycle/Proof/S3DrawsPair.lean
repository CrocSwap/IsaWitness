module
public import IsaWitness.Std.Cycle.Proof.S3DrawsAuto
import all IsaWitness.Std.Cycle.Proof.S3DrawsAuto
public import IsaWitness.Std.Arch.LoadStore.Pair.Defs
import all IsaWitness.Std.Arch.LoadStore.Pair.Defs

/-! # Draw safety of the GPR pair programs (census chunk budget)

`ds_cases` unfolds `LdstKit.pairStoreProg` / `pairLoadProg` at every concrete instance; `LoadStore_StpPost` alone
takes 61 s that way. These summary lemmas prove draw safety once, for all parameters, and `ds_cases_pair` applies
them before unfolding. -/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle.Proof.S3DrawsAuto

namespace IsaWitness.Std.Cycle.Proof.S3DrawsAuto

set_option maxRecDepth 16384 in
public theorem ds_pairStoreProg (dsz : Nat) (Rn Rt Rt2 : BitVec 5) (offset : BitVec 64) (post wb wbU rtU tc : Bool) :
    (LdstKit.pairStoreProg dsz Rn Rt Rt2 offset post wb wbU rtU tc).DrawsSafe := by
  repeat' (first | assumption | ds_kont | ds_safe | ds_step | (intro _) | split | contradiction | ds_delta)

set_option maxRecDepth 16384 in
public theorem ds_pairLoadProg (dsz : Nat) (signed : Bool) (Rn Rt Rt2 : BitVec 5) (offset : BitVec 64)
    (post wb wbU rtU tc : Bool) :
    (LdstKit.pairLoadProg dsz signed Rn Rt Rt2 offset post wb wbU rtU tc).DrawsSafe := by
  repeat' (first | assumption | ds_kont | ds_safe | ds_step | (intro _) | split | contradiction | ds_delta)

/-- `ds_cases` with the pair-program summaries tried first. -/
macro "ds_cases_pair" : tactic =>
  `(tactic| (
    intro c hc
    intros
    cases_head hc
    repeat' (rcases hc with _ | ⟨_, hc⟩)
    all_goals repeat' (first | assumption | ds_kont | ds_safe | (apply ds_pairStoreProg) | (apply ds_pairLoadProg) | ds_step | (intro _) | split | contradiction | ds_delta)))

end IsaWitness.Std.Cycle.Proof.S3DrawsAuto
