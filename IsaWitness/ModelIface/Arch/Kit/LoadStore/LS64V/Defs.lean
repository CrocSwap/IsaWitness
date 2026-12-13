/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Kit.LoadStore.LS64Store

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! # LOAD/STORE kit: ST64BV

`CheckST64BVEnabled` is `CheckLDST64BEnabled` with `EnASR` for `EnALS`, its draw at 2406 and the
syndrome zero:
`checkLSV_eq`, `lsvTrapProg`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.MemStep
open IsaWitness.Std.SimdAccess (el2At el2Sites hostAt hostSites hcrTge)
open IsaWitness.Std.Forms.Branch (hcrxAvailable)
open IsaWitness.Std.LdstKit.BigEnd (bigEndProg bigEndProg_run bigEndState_regs bigEndState bigEnd0)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

omit hMF in
/-- The `EnASR` bits, as "accesses trap". -/
def enASR1 (r : Regs) : Bool := _get_SCTLR_EL1_Type_EnASR (Register.SCTLR_EL1.get r) == 0#1
omit hMF in
def enASR2 (r : Regs) : Bool := _get_SCTLR_EL2_Type_EnASR (Register.SCTLR_EL2.get r) == 0#1
omit hMF in
def enASRx (r : Regs) : Bool := _get_HCRX_EL2_Type_EnASR (Register.HCRX_EL2.get r) == 0#1

omit hMF in
/-- The first decision: the `SCTLR` trap of the EL0 regime. -/
def lsvTrap1 (r : Regs) : Bool := if hostAt r then enASR2 r else enASR1 r
omit hMF in
/-- Whether the `HCRX_EL2` check applies: no `SCTLR` trap, EL2 enabled, not in host. -/
def lsvHcrx (r : Regs) : Bool := !lsvTrap1 r && el2At r && !hostAt r
omit hMF in
def lsvTrap (r : Regs) : Bool := if lsvHcrx r then !hcrxAvailable r || enASRx r else lsvTrap1 r
omit hMF in
def lsvEl (r : Regs) : BitVec 2 :=
  if lsvHcrx r then EL2 else if hostAt r then EL2 else if el2At r && hcrTge r then EL2 else EL1

omit hMF in
def lsvSites (r : Regs) : List Nat :=
  2406 :: hostSites r ++ (if hostAt r then [] else el2Sites r) ++
    (if lsvTrap1 r then [] else el2Sites r ++ (if el2At r then hostSites r else [])) ++
    (if lsvHcrx r then (if hcrxAvailable r then el2Sites r else []) else [])

omit hMF in
def lsvIss : BitVec 25 := Zeros (n := 25)

omit hMF in
/-- The LS64 trap record: `ExceptionSyndrome Exception_LDST64BTrap` with the syndrome `lsvIss`. -/
def lsvRec (r : ExceptionRecord) : ExceptionRecord :=
  { { r with exceptype := .Exception_LDST64BTrap, syndrome := 0#25 } with syndrome := lsvIss }

omit hMF in
/-- `LDST64BTrap el`: the syndrome draws (721, 137, 6), then `AArch64_TakeException` from `PC`. -/
def lsvTrapProg (el : BitVec 2) : Prog :=
  .choose 721 (.model .«ExceptionRecord») fun seed =>
  .choose 137 (.model .«PASpace») fun sp =>
  .choose 6 (.bits 56) fun pa =>
  .call (fun s =>
      .exc (.takeException el (lsvRec (SimdAccess.smTrapRecord seed sp pa)) s.regs._PC 0))
    (fun _ => .done)

omit hMF in
/-- `CheckST64BVEnabled` then `k`: the sites, then the trap or `k`. -/
def lsvCheck (k : Prog) : Prog :=
  .skip lsvSites <| .peek (fun r => (lsvTrap r, lsvEl r)) fun p =>
      if p.1 then lsvTrapProg p.2 else k

omit hMF in
/-- The `Rs` status write of ST64BV / ST64BV0 (skipped for `XZR`), then the SPE tail. -/
def statusProg (Rs : BitVec 5) (st : BitVec 64) : Prog :=
  if Rs.toNat = 31 then speTail else setX Rs st speTail

omit hMF in
/-- ST64BV: `lsvCheck`, the data draw 4988, the lanes, the base, `store64BRet`, the status write. -/
def stvProg (Rn Rt Rs : BitVec 5) (tc : Bool) : Prog :=
  lsvCheck <| .choose 4988 (.bits 512) fun d0 => .bump 4989 <| .bump 4990 <|
    accLS64Prog .MemOp_STORE tc fun acc => RangeTransfer.program 8 (st64Lower Rt) d0 fun data =>
      baseProg Rn fun addr => .call (fun _ => .mem (.store64BRet addr data acc)) (statusProg Rs)

end IsaWitness.Std.LdstKit
