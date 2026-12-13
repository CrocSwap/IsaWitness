/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.LS64V0.Defs
public import IsaWitness.ModelIface.Arch.Kit.LoadStore.LS64V

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! # LOAD/STORE kit: ST64BV0

`CheckST64BV0Enabled` at EL0: its draw (2407); the EL3 priority test (`EL3SDDUndefPriority` is
`false`, so it
never raises); the `EnAS0` copy of the `SCTLR` / `HCRX_EL2` decision (`lsoTrapB`, `lsoElB`); then,
if that does
not trap, the EL3 leg (`SCR_EL3.EnAS0`) to EL3, where `EL3SDDUndef` may make it UNDEFINED
(`checkLSO_eq`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.MemStep
open IsaWitness.Std.SimdAccess (el2At el2Sites hostAt hostSites hcrTge el3TrapUndefined)
open IsaWitness.Std.Forms.AddSubShift (rd64)
open IsaWitness.Std.Forms.Branch (hcrxAvailable)
open IsaWitness.Std.LdstKit.BigEnd (bigEndProg bigEndProg_run bigEndState_regs bigEndState bigEnd0)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

omit hMF in
/-- The `EnAS0` bits, as "accesses trap". -/
def enAS01 (r : Regs) : Bool := _get_SCTLR_EL1_Type_EnAS0 (Register.SCTLR_EL1.get r) == 0#1
omit hMF in
def enAS02 (r : Regs) : Bool := _get_SCTLR_EL2_Type_EnAS0 (Register.SCTLR_EL2.get r) == 0#1
omit hMF in
def enAS0x (r : Regs) : Bool := _get_HCRX_EL2_Type_EnAS0 (Register.HCRX_EL2.get r) == 0#1

omit hMF in
/-- The first decision: the `SCTLR` trap of the EL0 regime. -/
def lsoTrap1 (r : Regs) : Bool := if hostAt r then enAS02 r else enAS01 r
omit hMF in
/-- Whether the `HCRX_EL2` check applies: no `SCTLR` trap, EL2 enabled, not in host. -/
def lsoHcrx (r : Regs) : Bool := !lsoTrap1 r && el2At r && !hostAt r
omit hMF in
def lsoTrapB (r : Regs) : Bool := if lsoHcrx r then !hcrxAvailable r || enAS0x r else lsoTrap1 r
omit hMF in
def lsoElB (r : Regs) : BitVec 2 :=
  if lsoHcrx r then EL2 else if hostAt r then EL2 else if el2At r && hcrTge r then EL2 else EL1

omit hMF in
def lsoSites (r : Regs) : List Nat :=
  2407 :: hostSites r ++ (if hostAt r then [] else el2Sites r) ++
    (if lsoTrap1 r then [] else el2Sites r ++ (if el2At r then hostSites r else [])) ++
    (if lsoHcrx r then (if hcrxAvailable r then el2Sites r else []) else [])

omit hMF in
def lsoIss : BitVec 25 := Sail.BitVec.zeroExtend 1#1 25

omit hMF in
def lsoTrap (r : Regs) : Bool := lsoTrapB r || (Regime.haveEL r EL3 && scrAS0 r)
omit hMF in
def lsoEl (r : Regs) : BitVec 2 := if lsoTrapB r then lsoElB r else EL3
omit hMF in
/-- A trap to EL3 that `EL3SDDUndef` turns into UNDEFINED. -/
def lsoUndef (r : Regs) : Bool := !lsoTrapB r && el3TrapUndefined r

omit hMF in
/-- The LS64 trap record: `ExceptionSyndrome Exception_LDST64BTrap` with the syndrome `lsoIss`. -/
def lsoRec (r : ExceptionRecord) : ExceptionRecord :=
  { { r with exceptype := .Exception_LDST64BTrap, syndrome := 0#25 } with syndrome := lsoIss }

omit hMF in
/-- `LDST64BTrap el`: the syndrome draws (721, 137, 6), then `AArch64_TakeException` from `PC`. -/
def lsoTrapProg (el : BitVec 2) : Prog :=
  .choose 721 (.model .«ExceptionRecord») fun seed =>
  .choose 137 (.model .«PASpace») fun sp =>
  .choose 6 (.bits 56) fun pa =>
  .call (fun s =>
      .exc (.takeException el (lsoRec (SimdAccess.smTrapRecord seed sp pa)) s.regs._PC 0))
    (fun _ => .done)

omit hMF in
/-- `CheckST64BV0Enabled` then `k`: the sites, then UNDEFINED, the trap, or `k`. -/
def lsoCheck (k : Prog) : Prog :=
  .skip lsoSites <| .peek (fun r => (lsoTrap r, lsoUndef r, lsoEl r)) fun p =>
    if p.1 then (if p.2.1 then .raise (fun _ => .Error_Undefined ()) else lsoTrapProg p.2.2) else k

/-! ## The loop from lane 1 -/

omit hMF in
noncomputable def modelFrom {α : Type} (first count : Nat) (step : Int → α → SailM α) (accum : α) :
    SailM α :=
  forIn (RangeFold.boundsFrom first count) accum (fun i a => .yield <$> step i a)

/-! ## ST64BV0 -/

omit hMF in
/-- Lane 0 of ST64BV0: `ACCDATA_EL1[31:0]` below `X[t][63:32]`, over the value draw. -/
def lane0Val (v0 ad xt : BitVec 64) : BitVec 64 :=
  Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange v0 31 0 (Sail.BitVec.extractLsb ad 31 0))
      63 32
    (Sail.BitVec.extractLsb xt 63 32)

omit hMF in
def lane0 (d0 : BitVec 512) (v0 ad xt : BitVec 64) (be : Bool) : BitVec 512 :=
  Sail.BitVec.updateSubrange d0 63 0 (st64Val (lane0Val v0 ad xt) be)

omit hMF in
/-- ST64BV0: `lsoCheck`, the data and value draws (4991, 4993), the descriptor, `X[t]` and
`ACCDATA_EL1` into
lane 0, lanes 1..7, the base, `store64BRet`, the status write. -/
def stvoProg (Rn Rt Rs : BitVec 5) (tc : Bool) : Prog :=
  lsoCheck <| .choose 4991 (.bits 512) fun d0 => .bump 4992 <| .choose 4993 (.bits 64) fun v0 =>
    accLS64Prog .MemOp_STORE tc fun acc =>
      .peek (Forms.AddSubShift.rd64 Rt) fun xt =>
          .peek (fun r => Register.ACCDATA_EL1.get r) fun ad =>
        bigEndProg fun be =>
            RangeTransfer.programFrom 1 7 (st64Lower Rt) (lane0 d0 v0 ad xt be) fun data =>
          baseProg Rn fun addr => .call (fun _ => .mem (.store64BRet addr data acc)) (statusProg Rs)

/-! ## Reads and effects -/

omit hMF in
/-- ST64BV0 also reads the halting debug state (`EL3SDDUndef`) and `ACCDATA_EL1`. -/
def lsoReads : List Loc := ls64Reads ++ [.bBitVec_32 ._EDSCR, .bBitVec_64 .MDCCSR_EL0, .bBitVec_64
    .ACCDATA_EL1]

end IsaWitness.Std.LdstKit
