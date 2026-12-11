/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
public import IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.Arch.Memory.Internal.MemReadPair
import IsaWitness.Std.Arch.Exception.Internal.TranslateFault
import IsaWitness.Std.Arch.Translate.Internal.PropsWalk
public import IsaWitness.Std.UserView.Fetch.Internal.FetchBacking
public import IsaWitness.Std.UserView.Entry.Internal.SynchronousEntry
import all IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
public import IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Fetch.Internal.Fetch
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import IsaWitness.Std.UserView.Cycle.Internal.CycleEntryEpilogue
import IsaWitness.Std.UserView.Cycle.Internal.CycleFrameBase
import IsaWitness.Std.Arch.Exception.Internal.EntryIesbObserved
import all IsaWitness.Std.UserView.Fetch.Internal.FetchEntryLiveness
import all IsaWitness.Std.UserView.Entry.Internal.SynchronousEntry
import IsaWitness.Std.Arch.Exception.Internal.AbortHandoff
import IsaWitness.Std.Arch.Exception.Internal.EntryInterruptRoutes
import IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
public import IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
public import IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.S3Parts
import IsaWitness.Std.Cycle.Proof.EntrySyncEnd
public import IsaWitness.Std.Cycle.Proof.S6Exception
import IsaWitness.Std.Arch.Exception.Internal.DataAbortRecord
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
public import IsaWitness.Std.Cycle.Kit.Receipt.Internal.WriteReceipt
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
import IsaWitness.Std.Arch.Fetch.FetchTransport

/-!
# S3: ordered (acquire) data reads at a call state (PartTaken gap 4)

`memRead_runOK2` / `memReadP_runOK2` (S3ReadAbort) take `(acc.acqsc || acc.acqpc || acc.relsc) = false`, which the
acquire loads (LDAR, LDARB/H, LDLAR*, LDAPR, LDAPUR, LDAXP, ...) do not meet. The two proofs use that premise only for
the model's ordered-alignment gate. Here it is replaced by `orderedAligned`: an ordered access is aligned (the model's
alignment for the access). Unordered accesses meet it vacuously, so these are generalizations.

A misaligned ordered access takes the model's alignment-fault path (`AArch64_UnalignedAccessFaults` /
`orderedAlignmentFault`), which is not covered here.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

private theorem readAlignmentGuard_of_orderedAligned {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Translate.Cfg} (scope : Translate.InScope s va acc c)
    (data : Mem.Store.DataLoadAcc acc) (memory : Mem.Store.MemPremises s)
    (orderedAligned : (acc.acqsc || acc.acqpc || acc.relsc) = true → IsAligned__1 va n = true) :
    Translate.Proof.ReadAlignmentGuard s va n acc := by
  cases o : (acc.acqsc || acc.acqpc || acc.relsc)
  · exact Translate.Proof.readAlignmentGuard_of_unordered scope data memory o
  · exact Translate.Proof.readAlignmentGuard_of_aligned (orderedAligned o)

private theorem memRead_fault_entry_ord {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Translate.Cfg}
    (scope : Translate.InScope u va acc c)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (dataAcc : Mem.Store.DataLoadAcc acc)
    (orderedAligned : (acc.acqsc || acc.acqpc || acc.relsc) = true → IsAligned__1 va n = true)
    (quantity : Mem.Store.inQuantity16 va n) (memory : Mem.Store.MemPremises u)
    (faults : ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
      ∃ kind level, alt.outcome = .fault kind level) :
    ∃ tE, Mem_read va n acc u = .error (.User (.Error_ExceptionTaken ())) tE ∧ ReadAbortDone W sX tE := by
  have data : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases dataAcc.data with k | k <;> rw [k] <;> rfl
  exact Translate.Proof.memRead_quantity_fault_taken_with_terminal memory width noHalves
    (readAlignmentGuard_of_orderedAligned scope dataAcc memory orderedAligned) quantity
    (Translate.Proof.translateData_fault_taken_mem scope dataAcc.data (IsAligned__1 va n) faults
      (readAbort_entry hW ha64 h (IsAligned__1 va n) scope data))

public section

end


end IsaWitness.Std.Cycle.Proof
