// SharedISA Lean-side extra source for sail-arm 7d05816 (Doug H3). Inserted right
// after src/interface.sail. No 7d05816 source file is edited.
//
// CSDB has no constructor in sail-arm's (non-scattered) `union Barrier`, and a
// -splice file may only contain specs and functions, so the CSDB barrier gets its
// own one-constructor union here. It is emitted through its own Lean runtime hook (sail_barrier_ext, logging Event.barrierExt), not
// the Arch.barrier-typed sail_barrier (lean-sail integ-merge).
//
union BarrierExt = {
  Barrier_CSDB : unit,
}

val sail_barrier_ext = monadic {lean: "sail_barrier_ext"} : BarrierExt -> unit
