# Lane CO O6: multi-access read sections (LDP) for the seqlock snapshot

New note (the landed `CONCURRENCY-C3-RUNS.md` is owned by launch-1). It updates O6 there.

- `Release/Export/MemModelSeqlockSection.vdso_seqlock_snapshot_section` (std3) states the
  snapshot for EVERY data read event of the read section. That covers several reads of one
  `LDP` cycle and reads in different data cycles, all strictly between the two `DMB LD` cycles of
  the reader's thread. `section_snapshot` instantiates it on the rule-13 witness run.
- Pinned vDSO (build-id a0e5875f…, `__kernel_clock_gettime` 0x338-0x378):
  - Structure: `ldr` counter; `dmb ishld`; `ldr`, `ldp`, `ldp`, `ldp` data; `dmb ishld`; `ldr` counter.
  - Every ordering the snapshot uses is cross-cycle, with a barrier cycle in between. No ordering
    inside one `LDP` is needed or claimed: the halves are not single-copy atomic together, and the
    snapshot does not require that.
- Not covered: the counter-register read (`mrs cntvctss_el0`) and its ordering trick (`ldr xzr`).
  They concern monotonicity, not the snapshot.
- Status: O6 is CLOSED for the pinned vDSO's reader shape. A reader that needs ordering between
  two accesses of ONE instruction remains outside the theorem, and Arm gives no such ordering for
  `LDP`.
