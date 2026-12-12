/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.ReadCasesInst
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.DbgdtrWTdcc
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn13_op3
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.R07Op2Closed

/-!
# DISPRES W2 read instantiation, increment 1 (D350/D351)

Additive over `ReadCasesInst`: three of its open fields are filled with their case lemmas: `c7_op2` and `c0_op2` with
surge-stageb's `wrapRead_crn7_op2` / `wrapRead_crn0_op2` (c54436bf1f; the latter takes `TdccOnAt`), and `c13_op3` with
lane-c's `wrapRead_crn13_op3`. The cases still open are the fields of `ReadOpen1`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

public section

/-- The W2 read cases still open after increment 1. -/
structure ReadOpen1 (W : Footprint) (sX : State) : Prop where
  c9_op3 : ReadCase W sX 9 3
  c14_op3 : ReadCase W sX 14 3

/-- `ReadOpen` at a context from the newly closed cases and the remaining open ones. -/
theorem readOpen_of_open1 {W : Footprint} {sX : State} (ctx : SysRegCtx W sX) (hD : TdccOnAt W sX)
    (o : ReadOpen1 W sX) : ReadOpen W sX where
  c0_op2 := fun op0 op1 crn crm op2 t ht hAG hk hv =>
    wrapRead_crn0_op2 ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm hD op0 op1 crn crm op2 t ht hAG hk hv
  c7_op2 := fun op0 op1 crn crm op2 t ht hAG hk hv =>
    wrapRead_crn7_op2 ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv
  c9_op3 := o.c9_op3
  c13_op3 := fun op0 op1 crn crm op2 t ht hAG hk hv =>
    wrapRead_crn13_op3 ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv
  c14_op3 := o.c14_op3

end

end IsaWitness.Std.Cycle.Proof.SysGen

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- The open W2 read cases after increment 1, at every strong context. -/
abbrev ReadOpen1Pt : Prop := ∀ {W : Footprint} {sX : IsaWitness.Std.State}, DispPt W sX → SysGen.ReadOpen1 W sX

theorem readOpenPt_of_open1 (h : ReadOpen1Pt) : ReadOpenPt := fun P =>
  SysGen.readOpen_of_open1 (SysGen.sysRegCtx_of_gapCtx P.gap P.fp P.wd P.a64 P.spm) (tdccOnAt_of_atom P.gap P.tdcc) (h P)

end

end IsaWitness.Std.Cycle.Proof
