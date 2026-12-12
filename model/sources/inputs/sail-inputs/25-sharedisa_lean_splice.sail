// SharedISA Lean-side splice for sail-arm 7d05816 (Doug C18, H3). Applied with
// --splice; requires sharedisa_lean_extra.sail in the file list. No 7d05816 source
// file is edited.
//
// C18 exclusives: the IMPLEMENTATION DEFINED monitor stubs in impdefs.sail are
// constant (local/global pass = true, status = 0b0), so the STXR failure path is
// unreachable. Here each is an unconstrained choice (one labelled oracle draw per
// call site), so both success and failure outcomes are in the model.
// Isla (isla-consolidated/splice) splices IsExclusiveLocal only (input register,
// symbolic when unset); IsExclusiveGlobal and ExclusiveMonitorsStatus stay as in
// 7d05816 there.

val IsExclusiveLocal : forall 'processorid 'size.
  (FullAddress, int('processorid), int('size)) -> bool

function IsExclusiveLocal(paddress, processorid, size) = undefined : bool

val IsExclusiveGlobal : forall 'processorid 'size.
  (FullAddress, int('processorid), int('size)) -> bool

function IsExclusiveGlobal(paddress, processorid, size) = undefined : bool

val ExclusiveMonitorsStatus : unit -> bits(1)

function ExclusiveMonitorsStatus() = undefined : bits(1)

// H3 speculation barriers: stubs.sail returns () for both, so CSDB and SSBB
// leave no barrier event. SSBB uses the existing Barrier_SSBB constructor; CSDB
// uses Barrier_CSDB from sharedisa_lean_extra.sail.

val ConsumptionOfSpeculativeDataBarrier : unit -> unit

function ConsumptionOfSpeculativeDataBarrier() = sail_barrier_ext(Barrier_CSDB())

val SpeculativeStoreBypassBarrierToVA : unit -> unit

function SpeculativeStoreBypassBarrierToVA() = sail_barrier(Barrier_SSBB())

// Reals (Doug, integration): Sail's lib/real.sail declares sqrt pure; in Lean it is exact-or-error
// (RealInexact), so it is monadic here. Full Arm call sites: FPSqrt, RecipSqrtEstimate.

val sqrt = monadic {lean: "sqrt_real"} : real -> real
