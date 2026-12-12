/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3EsbInventoryBase
public import IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
public import IsaWitness.Std.Forms.System.FeatureHints
public import IsaWitness.Std.Forms.System.FixedHints
public import IsaWitness.Std.Forms.System.Hint
public import IsaWitness.Std.Forms.System.Csdb
import all IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3EsbInventoryBase
import all IsaWitness.Std.Forms.System.Hint.Defs
public import IsaWitness.Std.Forms.System.KeyedWitness
import all IsaWitness.Std.Forms.System.KeyedWitness
import all IsaWitness.Std.Forms.System.Registers

/-! # S3: the six `userSys`-calling forms other than `ESB` make no hint-`ESB` call (cleanup 3.5) -/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Cycle.Proof.S3CallArgsAuto

namespace IsaWitness.Std.Cycle.Proof.S3EsbForms
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

macro "ne_cases" : tactic =>
  `(tactic| (
    intro c hc _ _ _
    cases_head hc
    repeat' (rcases hc with _ | ⟨_, hc⟩)
    all_goals repeat' (first | ca_wrap | ca_step | ca_call | ca_kont | (intro _) | split | contradiction | ca_delta)))

public section

/-- The generic `HINT` form's call cases are `WFE`, `WFI` and `SEVL`, never `ESB`. -/
theorem hint_kind_ne_esb {a : BitVec 4} {b : BitVec 3} {op : SystemHintOp}
    (h : Forms.System.Hint.kind a b = .call op) : op ≠ .SystemHintOp_ESB := by
  unfold Forms.System.Hint.kind at h
  split at h <;> first | (cases h; done) | (cases h; exact fun h => SystemHintOp.noConfusion h)

theorem notEsb_hint {op : SystemHintOp} (h : op ≠ .SystemHintOp_ESB) (u : State) :
    NotEsbCall u (Call.userSys (.hint op)) := by
  cases op <;> simp_all [NotEsbCall]


theorem ne_Chkfeat : NoEsbProgs Forms.System.Chkfeat.witness := by
  unfold NoEsbProgs; ca_cases
  all_goals simp [NotEsbCall]

theorem ne_Csdb : NoEsbProgs Forms.System.Csdb.witness := by
  unfold NoEsbProgs; ca_cases
  all_goals simp [NotEsbCall]

theorem ne_Hint : NoEsbProgs Forms.System.Hint.witness := by
  unfold NoEsbProgs; ca_cases
  all_goals first | (simp [NotEsbCall]; done) | exact notEsb_hint (hint_kind_ne_esb (by assumption)) _

theorem ne_Sevl : NoEsbProgs Forms.System.Sevl.witness := by
  unfold NoEsbProgs; ca_cases
  all_goals simp [NotEsbCall]

theorem ne_Wfe : NoEsbProgs Forms.System.Wfe.witness := by
  unfold NoEsbProgs; ca_cases
  all_goals simp [NotEsbCall]

theorem ne_Wfi : NoEsbProgs Forms.System.Wfi.witness := by
  unfold NoEsbProgs; ca_cases
  all_goals simp [NotEsbCall]


/-- D238 (1): the keyed Mrs witness makes `.userSys` read/write/dcZva calls, never an ESB hint. -/
theorem ne_Mrs_keyed : NoEsbProgs Forms.System.Mrs.keyedWitness := by
  unfold NoEsbProgs; ca_cases
  all_goals simp [NotEsbCall]

/-- D238 (1): the keyed Msr witness makes `.userSys` read/write/dcZva calls, never an ESB hint. -/
theorem ne_Msr_keyed : NoEsbProgs Forms.System.Msr.keyedWitness := by
  unfold NoEsbProgs; ca_cases
  all_goals simp [NotEsbCall]


end

end IsaWitness.Std.Cycle.Proof.S3EsbForms
