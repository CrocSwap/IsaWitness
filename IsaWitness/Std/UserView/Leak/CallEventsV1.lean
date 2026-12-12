/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Lift
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Read
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Mem
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1R
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1NonMem

/-!
# CallEventsV1: the public interface (lane A census A22)

**The memory-call results here are VACUOUS (decision 278).** `DataMemRelease` and so `RelWB` are unsatisfiable
(lane-a2). The repaired statements, with the same names, are in namespace `IsaWitness.Std.Leak.Rel2`, imported
through `IsaWitness.Std.UserView.Leak.CallEventsRel2`.

The single import for the CallEventsV1 call-level byte facts (decisions 222, 233). The proofs live in
`Leak/Internal/Leak/CallEventsV1*`; this module re-exports their statements and the definitions they mention,
all in namespace `IsaWitness.Std.Leak`.

Bytes of a run: `runBytes s t := traceBytes (dataVATraceV2 (eventDelta s t))`, the explicit data-VA accesses
appended between `s` and `t`; `accBytes` renders a predicted access list the same way.

* Program lift, ok path: `prog_callBytesOk` (accesses per call from the registers, `AccFn`) and the result-aware
  `prog_callBytesOkR` (`AccFnR`, which also sees the call's return value; it is needed for compare-and-swap).
  If every call reached on the ok path satisfies `CallBytesOk(R)`, then
  `runBytes s t = accBytes (accLog(R) H A p s)` and `EventsPrefix s t`.
* Memory calls: `memCallV1_bytes` (calls in `MemV1`, accesses `memAccs`) and `memCallV1R_bytes` (`MemV1R`,
  `memAccsR`, which adds the atomics), both under `RelWB s` (release data memory, user data write-back).
* Atomics: `memAtomic_trace` (a read access and, unless `atomicCmpFail`, a write access at the same VA);
  `atomicCmpFail` is true exactly for a failed CAS / GCSSS1 compare.
* Non-memory calls: `nonMemV1_bytes` (barriers and `userSys` register reads and writes: no data bytes).
* Single accesses: `memSingle_read_trace_wb`, `memSingle_set_trace_wb` (under `UserDataWB`).

Not covered: the error path (R10), the "no data bytes" facts for query, pac, keyed, hint, profile, debug, msrImm,
timedWait and failDsbTransaction calls, and exc and defect calls; DC ZVA bytes are pipeline's (decision 240).
-/
