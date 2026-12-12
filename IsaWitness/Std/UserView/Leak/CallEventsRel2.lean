/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischargeRel2
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1ReadRel2
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1MemRel2
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1RRel2
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemReleaseClassRel2

/-!
# CallEvents and data-memory release, repaired (decision 278)

`IsaWitness.Std.Leak.DataMemRelease` (V1) is unsatisfiable (lane-a2): its pure sub-step fixed only registers and
memory, so a reach could fabricate any event log. Every statement assuming it, `RelWB` and the CallEventsV1 memory
results included, is vacuous.

This module re-exports the repaired chain. It uses the same declaration names in namespace
`IsaWitness.Std.Leak.Rel2`.

* `Rel2.isReleaseAccType`: a `GPR` or `ASIMD` descriptor (V1's `isReleaseAccType`) that is also Non-secure and plain
  (no transactional, nonfault, firstfault, ls64, tagaccess or a32lsmd), i.e. the access fields of
  `Translate.InScope`. The kits' descriptors satisfy it at a release state: `accGPR0_release`, `accASIMD0_release`.
* `Rel2.MemSingleStep`: the pure sub-step also keeps the event log (`t.events = s.events`). The `MemSingle` sub-steps
  use EL0 release descriptors only (`acc.el = EL0` and `isReleaseAccType acc`).
* `Rel2.DataMemCtrl`: `noGicTrans`, `noUartTrans` and `noGicWalk` apply only at states with the release state's
  memory and `RegsNear` registers (the same registers, or those with only the exclusive monitor changed), and to
  EL0 release descriptors. `noGicTrans` and `noUartTrans` also require a non-faulting result, because a fault's
  address descriptor has an undefined physical address. New register facts: `security0` is Non-secure, there is
  no AArch32 above EL0, AArch64 EL0, a valid security encoding, and `PSTATE.nRW = 0`.
* `Rel2.DataMemRelease`, `Rel2.RelWB`: as in V1, over the repaired step and controls.
* Re-proved over them, with V1's statements otherwise unchanged:
  - `Rel2.memSingle_read_trace_wb` / `memSingle_set_trace_wb`, over `Rel2.isReleaseAccType`;
  - `Rel2.memRead2_bytes_wb` / `memSet2_bytes_wb`;
  - `Rel2.memCallV1_bytes` / `memCallV1R_bytes` (over `Rel2.MemV1` / `Rel2.MemV1R`, i.e. Rel2 descriptors);
  - the paired discharge `Rel2.releaseMemCallPairSound` (the `CycleMemCallDischarge` pair lemmas; `memRead2_pair`
    and `memSingle_read_pair` now also take `isReleaseAccType acc`);
  - the per-form release table `Rel2.dataMemCycleCertified_lookup`.

Non-vacuity: a GB10 witness of `Rel2.DataMemRelease` is a separate deliverable of decision 278.
-/
