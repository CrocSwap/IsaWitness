/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3DebugTxUnreachable
public import IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
public import IsaWitness.Std.Cycle.Proof.S3TakenOutcome
public import IsaWitness.Std.Cycle.Proof.S3GapCtx
import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.OutcomeFootprint
import all IsaWitness.Std.Cycle.Proof.S3TakenFp

/-!
# S3 Gap 14: `failDsbTransaction` is unreachable (decisions 111/112)

`PartTakenQ u .failDsbTransaction` is `DsbBody.inTransaction u.regs = true`. With no open transaction at the
execute state (`NoTx sX.regs`, supplied at assembly by `noTx_of_reachExec`) and `FeatureImpl`, `TSTATE` outside
the write footprint, `ExecInvW W sX u` carries `NoTx` to `u`, so `inTransaction_false` refutes the premise.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms IsaWitness.Std.Forms.System IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

private theorem restore_feat_not_mem (fp : Footprint) (hnot : Loc.field .FeatureImpl ∉ fp) (r1 r2 : Regs) :
    (Footprint.restore fp r1 r2).FeatureImpl = r2.FeatureImpl := by
  induction fp generalizing r2 with
  | nil => rfl
  | cons l ls ih =>
    have h1 : l ≠ Loc.field .FeatureImpl := fun h => hnot (h ▸ List.mem_cons_self ..)
    have h2 : Loc.field .FeatureImpl ∉ ls := fun h => hnot (List.mem_cons_of_mem _ h)
    change (Footprint.restore ls r1 (l.copy r1 r2)).FeatureImpl = r2.FeatureImpl
    rw [ih h2]
    cases l with
    | field f => cases f <;> first | rfl | exact absurd rfl h1
    | pstate p => cases p <;> rfl
    | _ => rfl

private theorem restore_tstate_not_mem (fp : Footprint) (hnot : Loc.field .TSTATE ∉ fp) (r1 r2 : Regs) :
    (Footprint.restore fp r1 r2).TSTATE = r2.TSTATE := by
  induction fp generalizing r2 with
  | nil => rfl
  | cons l ls ih =>
    have h1 : l ≠ Loc.field .TSTATE := fun h => hnot (h ▸ List.mem_cons_self ..)
    have h2 : Loc.field .TSTATE ∉ ls := fun h => hnot (List.mem_cons_of_mem _ h)
    change (Footprint.restore ls r1 (l.copy r1 r2)).TSTATE = r2.TSTATE
    rw [ih h2]
    cases l with
    | field f => cases f <;> first | rfl | exact absurd rfl h1
    | pstate p => cases p <;> rfl
    | _ => rfl

/-- `ExecInvW W sX u` keeps `NoTx` from `sX` to `u` when `FeatureImpl` and `TSTATE` are outside `W`. -/
theorem noTx_of_execInvW {W : Footprint} (hF : Loc.field .FeatureImpl ∉ W) (hT : Loc.field .TSTATE ∉ W)
    {sX u : IsaWitness.Std.State} (hTx : NoTx sX.regs) (hI : ExecInvW W sX u) : NoTx u.regs :=
  noTx_congr
    ((restore_feat_not_mem W hF sX.regs u.regs).symm.trans (congrArg Regs.FeatureImpl (execInvW_iff.1 hI).2))
    ((restore_tstate_not_mem W hT sX.regs u.regs).symm.trans (congrArg Regs.TSTATE (execInvW_iff.1 hI).2)) hTx

/-- Neither `FeatureImpl` nor `TSTATE` is a form or call write: `execWritesFp (ws ++ callWrites cs)` with
`ws ⊆ Cycle.takenLocs` (`GapCtx.foot`, option A) and every `callKindWrites k` avoiding `l`. -/
private theorem gapCtx_not_mem {W : Footprint} {sX : IsaWitness.Std.State} (h : GapCtx W sX) (l : Loc)
    (hd : l ∉ Cycle.takenLocs) (hS : l ≠ .bInt .SEE) (hc : ∀ k, l ∉ callKindWrites k) : l ∉ W := by
  obtain ⟨ws, cs, rfl, hws⟩ := h.foot
  intro hl
  unfold execWritesFp at hl
  rcases List.mem_insert_iff.1 hl with h | h
  · exact hS h
  rcases List.mem_append.1 h with h | h
  · exact hd (hws l h)
  · unfold callWrites at h
    obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 h)
    exact hc k hk

/-- **Gap 14**: `failDsbTransaction` never runs under `PartTakenQ`. Only the standard `GapCtx` premise:
`NoTx sX` from the reach (`noTx_of_reachExec`), the footprint shape from `GapCtx.foot`. -/
theorem failDsbTransaction_gap {W : Footprint} {sX u : IsaWitness.Std.State} (hC : GapCtx W sX)
    (hI : ExecInvW W sX u) (hQ : PartTakenQ u Call.failDsbTransaction) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) (Call.failDsbTransaction.run u) := by
  obtain ⟨inv, s, c, acc0, sF, drawn, w, H, hReach⟩ := hC.reach
  have hTx := (noTx_of_reachExec inv s c acc0 H.toS3HypBase sF sX drawn w hReach).1
  have hF : Loc.field .FeatureImpl ∉ W :=
    gapCtx_not_mem hC _ (by decide) (by decide) (fun k => by cases k <;> simp [callKindWrites, CycleAmbient])
  have hT : Loc.field .TSTATE ∉ W :=
    gapCtx_not_mem hC _ (by decide) (by decide) (fun k => by cases k <;> simp [callKindWrites, CycleAmbient])
  have hQ' : DsbBody.inTransaction u.regs = true := hQ
  rw [inTransaction_false (noTx_of_execInvW hF hT hTx hI)] at hQ'
  exact absurd hQ' (by decide)

end
end IsaWitness.Std.Cycle.Proof
