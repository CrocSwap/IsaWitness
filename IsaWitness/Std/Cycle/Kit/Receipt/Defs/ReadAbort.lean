/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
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
public import IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
public import IsaWitness.Std.Cycle.Kit.Receipt.Internal.WriteReceipt
public import IsaWitness.Std.Cycle.Proof.S3CensusFpCore
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
import IsaWitness.Std.Arch.Fetch.FetchTransport

/-! Definitions of `IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort` (H6 split). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false
public section
/-- The abort continuation, with the abort state's memory: some alternative of the walk from `s` supplies the
update applied to `s`'s memory; tags are `s`'s. -/
def DataAbortEntryMem (terminal : State → Prop) (s : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg)
    (aligned : Bool) : Prop :=
  ∀ (fault : FaultRecord) (before : State),
    Exception.TranslationFaultShape fault → fault.access = acc → before.regs = s.regs →
    (∃ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts, before.mem = applyUpdate c.ee s.mem alt.update) →
    before.tags = s.tags →
    ∃ final, AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) final ∧ terminal final

end
end IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem IsaWitness.Std.Regime
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
open IsaWitness.Std.UserView.Decode
set_option autoImplicit false
public section
/-- The write footprint `W` is canonical against entry at both target levels (H1, decision 122). Locations entry
already restores (Z registers via `sveFp`, PSTATE masks, PC and branch bookkeeping) may also appear in `W`: only the
deduplicated combined footprint must be pairwise disjoint and duplicate-free (`S3CensusFpCore.WriteFpOKDedup`). A
footprint disjoint from entry qualifies (`writeFpOK_of_strict`). -/
def WriteFpOK (W : Footprint) : Prop :=
  IsaWitness.Std.Cycle.Proof.S3CensusFpCore.WriteFpOKDedup W ∧ W.Pairwise Disj ∧ W.Nodup

/-- What a taken data abort at a call state establishes: the relaxed outcome measured from the instruction start
`sX`, and the cycle end. -/
def ReadAbortDone (W : Footprint) (sX tE : State) : Prop :=
  Cycle.ExceptionOutcomeTaken W .dataAbort sX tE ∧ ∃ t, SyncEnd tE t ∧ EdscrOk t

end
end IsaWitness.Std.Cycle.Proof
