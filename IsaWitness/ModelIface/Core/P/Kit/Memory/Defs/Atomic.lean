/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.Memory.Defs.Atomic
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Atomic
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Ordered

@[expose] public section

/-!
# LOAD/STORE kit: LSE Atomics (`CAS*`, `LDADD*`..`LDUMIN*`, `SWP*`)

Provides:
* `casSingleProg` / `casSingle_run`: single-register compare-and-swap (`CAS`, `CASB`, `CASH`, all
acq/rel variants).
* `atomicLdProg` / `atomicLd_run`: atomic load/store arithmetic & logical (`LDADD*`, `LDCLR*`,
`LDEOR*`, `LDSET*`,
  `LDSMAX*`, `LDSMIN*`, `LDUMAX*`, `LDUMIN*`, plus `ST*` when `Rt = 31`).
* `swpSingleProg` / `swpSingle_run`: atomic swap (`SWP`, `SWPB`, `SWPH`, all acq/rel variants).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.MemStep IsaWitness.Std.Mem
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit
noncomputable section


/-! ## Compare-and-Swap (`CAS`, `CASB`, `CASH`) -/

/-! ## Atomic Load/Store Ops (`LDADD*`, `LDCLR*`, `LDEOR*`, `LDSET*`, `LDSMAX*`, `LDSMIN*`,
  `LDUMAX*`, `LDUMIN*`) -/


/-! ## Atomic Swap (`SWP`, `SWPB`, `SWPH`) -/

end
end IsaWitness.Std.LdstKit

namespace IsaWitness.Std.LdstKit

/-- Kit-level atomic operation tag (keeps `MemAtomicOp_*` out of `Forms/`). -/
inductive AtomicOp where
  | add | clr | eor | set | smax | smin | umax | umin

def AtomicOp.toMem : AtomicOp → ArmFull.MemAtomicOp
  | .add  => .MemAtomicOp_ADD
  | .clr  => .MemAtomicOp_BIC
  | .eor  => .MemAtomicOp_EOR
  | .set  => .MemAtomicOp_ORR
  | .smax => .MemAtomicOp_SMAX
  | .smin => .MemAtomicOp_SMIN
  | .umax => .MemAtomicOp_UMAX
  | .umin => .MemAtomicOp_UMIN

end IsaWitness.Std.LdstKit
