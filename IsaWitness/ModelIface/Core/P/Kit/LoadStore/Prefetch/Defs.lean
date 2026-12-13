/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.AddSubExtend.Extend
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Writeback
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Normal
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Literal
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.RegOffset
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Effects
public import IsaWitness.ModelIface.Core.P.Model.SimdAccess

@[expose] public section

/-! # LOAD/STORE kit: prefetch (PRFM, PRFUM)

A prefetch is the single-register body with `MemOp_PREFETCH`: the access descriptor and the base
address (no SP
alignment check), then `Prefetch`, which draws its hint (site 2460) and does nothing else
(`Hint_Prefetch` is a
no-op): `prefetch_run`. The prefetch forms have no writeback.

* `prefetchB_run`: `ldstBody` with `MemOp_PREFETCH` as `prefetchProg`; `prefetchN_run` (PRFUM, the
unscaled
  execute) and `prefetchU_run` (PRFM immediate: `execute_..._immediate_unsigned` is `ldstBody 4678
  4679`,
  `unsigned_eq`); `litPrefetch_run` (PRFM literal, at `PC + offset`) as `litPrefetchProg`;
  `prefetchR_run` (PRFM register: `ExtendReg`,
  then the body at 4546/4547) as `regPrefetchProg`; `rangePrefetch_run` (RPRFM) as
  `rangePrefetchProg`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep IsaWitness.Std.Mem
    IsaWitness.Std.MemStep
open IsaWitness.Std.Forms.AddSubShift
open IsaWitness.Std.SimdAccess (lift_ok)
open IsaWitness.Std.Forms.AddSubExtend (extendSites extendReg_run)
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit
noncomputable section

/-- The base address of a prefetch: SP (no alignment check) or `X[n]`. -/
@[expose]
def pbaseProg (Rn : BitVec 5) (k : BitVec 64 → Prog) : Prog :=
  if Rn.toNat = 31 then .peek (fun r => r.SP_EL0) k else .peek (rd64 Rn) k

/-- A prefetch (no writeback): draws, the access descriptor, the base, the hint draw, the SPE tail.
  -/
@[expose]
def prefetchProg (l1 l2 : Nat) (Rn : BitVec 5) (tc : Bool) : Prog :=
  .bump l1 <| .bump l2 <|
  accGPRProg .MemOp_PREFETCH false false tc fun _ =>
  pbaseProg Rn fun _ => .bump 2460 speTail

def unsMsgS : String := "sail-inputs/15-instrs64.sail:39819.72-39819.73"
def unsMsgZ : String := "sail-inputs/15-instrs64.sail:39822.73-39822.74"

/-- A literal prefetch: `PC`, the data draw (4462), the access descriptor, the hint draw, the SPE
  tail. -/
@[expose]
def litPrefetchProg : Prog :=
  .peek (fun r => r._PC) fun _ =>
  .bump 4462 <|
  accGPRProg .MemOp_PREFETCH false false false fun _ =>
  .bump 2460 speTail

/-- A register-offset prefetch: `X[m]` (its extension's draws), then the prefetch body at 4546/4547.
  -/
@[expose]
def regPrefetchProg (Rn Rm : BitVec 5) (tc : Bool) : Prog :=
  .peek (rd64 Rm) fun _ => bumps extendSites (prefetchProg 4546 4547 Rn tc)

/-- RPRFM: the base (`SP` unchecked, or `X[n]`), the metadata `X[m]`, the reuse draw (4739,
overwritten), and the
range hint, which does nothing. -/
@[expose]
def rangePrefetchProg (Rn Rm : BitVec 5) : Prog :=
  pbaseProg Rn fun _ => .peek (rd64 Rm) fun _ => .bump 4739 .done

end
end IsaWitness.Std.LdstKit
