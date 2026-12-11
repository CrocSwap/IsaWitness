module
public import IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Proof.S3PartTaken

/-! # Gap 9 (`memOpenKinds`) at `PartTakenQ`

Every open `Mem.Call` kind is unreachable under `PartTakenQ`: `atomicRCW`, `tagRead` and `tagWrite` have `Q = False`;
`load64B`/`store64B` need `FEAT_LS64 = true` against the hypothesis `FEAT_LS64 = false`; `store64BRet` needs
`FEAT_LS64_V ∨ FEAT_LS64_ACCDATA` against both being off (decision 15, threaded in `s3_partTaken_of_gaps`). -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

theorem memOpenKinds_gap {W : Footprint} {sX u : IsaWitness.Std.State} :
    WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX →
    ExecInvW W sX u →
    (∀ {k : Nat} (va : BitVec 64) (cmp op : BitVec k) (acc : AccessDescriptor),
      PartTakenQ u (.mem (.atomicRCW va cmp op acc)) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.atomicRCW va cmp op acc)).run u)) ∧
    (∀ va acc, PartTakenQ u (.mem (.tagRead va acc)) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.tagRead va acc)).run u)) ∧
    (∀ va acc tag, PartTakenQ u (.mem (.tagWrite va acc tag)) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.tagWrite va acc tag)).run u)) ∧
    (∀ va acc, featureAt u.regs .FEAT_LS64 = false → PartTakenQ u (.mem (.load64B va acc)) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.load64B va acc)).run u)) ∧
    (∀ va v acc, featureAt u.regs .FEAT_LS64 = false → PartTakenQ u (.mem (.store64B va v acc)) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.store64B va v acc)).run u)) ∧
    (∀ va v acc, featureAt u.regs .FEAT_LS64_V = false ∧ featureAt u.regs .FEAT_LS64_ACCDATA = false →
      PartTakenQ u (.mem (.store64BRet va v acc)) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX) ((Call.mem (.store64BRet va v acc)).run u)) := by
  intro _ _ _ _ _
  refine ⟨fun _ _ _ _ hq => (hq : False).elim, fun _ _ hq => (hq : False).elim,
    fun _ _ _ hq => (hq : False).elim, fun _ _ hf hq => ?_, fun _ _ _ hf hq => ?_, fun _ _ _ hf hq => ?_⟩
  · change featureAt u.regs .FEAT_LS64 = true at hq
    rw [hf] at hq; cases hq
  · change featureAt u.regs .FEAT_LS64 = true at hq
    rw [hf] at hq; cases hq
  · change featureAt u.regs .FEAT_LS64_V = true ∨ featureAt u.regs .FEAT_LS64_ACCDATA = true at hq
    rw [hf.1, hf.2] at hq; simp at hq


/-- Gap 3 at `PartTakenQ`: the `Exc` clause of `PartTakenQ` is the gap's conclusion. -/
theorem excArgs_gap {W : Footprint} {sX u : IsaWitness.Std.State} (e : Exc) :
    ExecInvW W sX u → PartTakenQ u (.exc e) → ExcCallPremise u e ∨ EL3TrapCallR u e :=
  fun _ hq => hq

/-- Gap 8 at `PartTakenQ`: the GCS clauses of `PartTakenQ` are the gap's conclusion. -/
theorem memGcsGuard_gap {W : Footprint} {sX u : IsaWitness.Std.State} :
    ExecInvW W sX u →
    (∀ v, PartTakenQ u (.mem (.gcsPush v)) → Forms.Branch.gcsPushAt u.regs = true) ∧
    (∀ v kind, PartTakenQ u (.mem (.gcsPop v kind)) → Forms.Branch.gcsPushAt u.regs = true) :=
  fun _ => ⟨fun _ hq => hq, fun _ _ hq => hq⟩

end

end IsaWitness.Std.Cycle.Proof
