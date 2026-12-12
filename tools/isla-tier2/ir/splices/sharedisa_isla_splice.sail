// SharedISA Isla splice for sail-arm 7d05816 (Doug C21, C18). Applied as an
// additional -splice after the upstream src/isla_splice.sail; no 7d05816 source
// file is edited.
//
// Hook: exclusive-store monitor outcome (needed for C18: STXR success AND
// failure must both be checkable). In 7d05816 the IMPLEMENTATION DEFINED stub
// IsExclusiveLocal (impdefs.sail) is constantly true, so the failure path of
// AArch64_ExclusiveMonitorsPass is unreachable. Here the local monitor result
// is read from an explicit input register:
//   -R __sharedisa_exclusive_local_pass=true   -> store-exclusive succeeds (status 0)
//   -R __sharedisa_exclusive_local_pass=false  -> store-exclusive fails   (status 1, no write)
//   unset                                      -> symbolic: Isla explores both outcomes
// Unlike the retired 111345b hook (__exclusive_always_succeeds, which returned
// undefined before the alignment/translation checks), the alignment fault,
// IsExclusiveVA, translation-fault and ClearExclusiveLocal steps of
// AArch64_ExclusiveMonitorsPass stay exactly as in 7d05816.

// C25 (P14, 2026-11-05): IsExclusiveGlobal and ExclusiveMonitorsStatus are input registers too, so
// Isla matches the Lean splice (sharedisa_lean_splice.sail), where all three hooks are unconstrained
// (one labelled oracle draw per call). Each hook is called at most once per store-exclusive, so an
// input register (symbolic when unset) has the same outcome set as a per-call undefined.
//   -R __sharedisa_exclusive_global_pass=true|false  (consulted only if local passed and shareability != NSH)
//   -R __sharedisa_exclusive_status=0b0|0b1          (Ws after a passing store; the 7d05816 stub is 0b0)
// (registers __sharedisa_exclusive_local_pass, __sharedisa_exclusive_global_pass : bool and
//  __sharedisa_exclusive_status : bits(1) are declared in sharedisa_isla_regs.sail)

val IsExclusiveLocal : forall 'processorid 'size.
  (FullAddress, int('processorid), int('size)) -> bool

function IsExclusiveLocal(paddress, processorid, size) = __sharedisa_exclusive_local_pass

val IsExclusiveGlobal : forall 'processorid 'size.
  (FullAddress, int('processorid), int('size)) -> bool

function IsExclusiveGlobal(paddress, processorid, size) = __sharedisa_exclusive_global_pass

val ExclusiveMonitorsStatus : unit -> bits(1)

function ExclusiveMonitorsStatus() = __sharedisa_exclusive_status
