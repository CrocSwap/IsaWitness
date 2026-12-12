/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Std.Cycle.Proof.S3SysRegClose
public import IsaWitness.Std.Cycle.Proof.S3SysSpmCfgV2
import all IsaWitness.Std.Cycle.Proof.S3SysRegClose

/-!
# Decision 313 (DISPRES W10/W11): the gap-11R hook over `GapCtxV2`

`sysRegCallsT_of_dispatchQS` with the dispatch hook and the call-site context over `GapCtxV2` (the gap context whose
cycle start has `KernelMaintainedCfgV2`, so `SpmOffAt` is derived, not assumed). New file only.
-/

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- **Gap 11R at `Q ∧ S`, v2** (decision 313): `sysRegCallsT_of_dispatchQS` over `GapCtxV2`. -/
theorem sysRegCallsT_of_dispatchQSV2 {S : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop}
    (hDisp : ∀ {W : Footprint} {sX : IsaWitness.Std.State}, GapCtxV2 W sX → WriteFpOK W → W.Pairwise Exception.Disj →
      sX.regs.PSTATE.nRW = 0#1 → SysRegDispatchOK W sX) :
    ∀ {W : Footprint} {sX u : IsaWitness.Std.State} (op : SysOp), GapCtxV2 W sX → PartTakenTerm (Call.sys op) →
      (∀ f o, op ≠ .writePState f o) →
      WriteFpOK W → W.Pairwise Exception.Disj → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX →
      UserView.CycleInterruptEntryConfig u.regs → EL3TrapsAt W sX → ExecInvW W sX u →
      (PartTakenQ u (.sys op) ∧ S u (.sys op)) →
      RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys op).run u) :=
  fun op hC hT hne hW hD ha64 _ _ _ hI hQ =>
    sysRegCallsT_gap op hT hne hI (hDisp hC hW hD ha64) (sysRegTScope_of_partTakenQ op hQ.1)

end IsaWitness.Std.Cycle.Proof
