/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Closed
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_rest
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_op0other
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn1_op2
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn2_op2
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn4_op2
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn5_op2
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn9_op2
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn10_op2
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn12_op2
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn13_op2
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn14_op2
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn1_op3
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.wrapRead_crn4_op3
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.R2Wrapper
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.R7Wrapper
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.R8Op2
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.R8Op3
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.R10Wrapper
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.R12Wrapper
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.R0Wrapper
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.R5Op3
import all IsaWitness.Std.Cycle.Proof.S3SysRegDispatchV2
import all IsaWitness.Std.Cycle.Proof.S3SysRegClose

/-!
# DISPRES W2 read instantiation (D338)

`SysGen.ReadCases` from the merged W2 case lemmas (surge-stageb 7aad4a798c, lane-a3 7a65f3a089 / bc7dbafefd, lane-c 1845bf20c9 / f8e676913f; as in lane-c's handoff 665bcd7510).
The cases not yet closed are the fields of `ReadOpen`; each is the case lemma's own statement at the context. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

public section

/-- The W2 read cases still open (each `crnK_opV`). -/
structure ReadOpen (W : Footprint) (sX : State) : Prop where
  c0_op2 : ReadCase W sX 0 2
  c7_op2 : ReadCase W sX 7 2
  c9_op3 : ReadCase W sX 9 3
  c13_op3 : ReadCase W sX 13 3
  c14_op3 : ReadCase W sX 14 3

/-- `ReadCases` at a context from the closed case lemmas and the open ones. -/
theorem readCases_of_ctx {W : Footprint} {sX : State} (ctx : SysRegCtx W sX) (o : ReadOpen W sX) : ReadCases W sX :=
  readCases_mk
    o.c0_op2
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn0_op3_closed ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn1_op2 ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn1_op3 ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn2_op2 ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn2_op3_closed ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn4_op2 ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn4_op3 ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn5_op2 ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn5_op3_closed ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    o.c7_op2
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn7_op3_closed ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn8_op2_closed ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn8_op3_closed ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn9_op2 ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    o.c9_op3
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn10_op2 ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn10_op3_closed ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn12_op2 ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn12_op3_closed ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn13_op2 ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    o.c13_op3
    (fun op0 op1 crn crm op2 t ht hAG hk hv => wrapRead_crn14_op2 ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG hk hv)
    o.c14_op3
    (fun op0 op1 crn crm op2 t ht hAG c0 c1 c2 c4 c5 c7 c8 c9 c10 c12 c13 c14 => wrapRead_rest ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG c0 c1 c2 c4 c5 c7 c8 c9 c10 c12 c13 c14)
    (fun op0 op1 crn crm op2 t ht hAG c2 c3 => wrapRead_op0other ctx.fp ctx.a64 ctx.wd ctx.t3 ctx.perf ctx.spm op0 op1 crn crm op2 t ht hAG c2 c3)

end

end IsaWitness.Std.Cycle.Proof.SysGen

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- The open W2 read cases at every strong context. -/
abbrev ReadOpenPt : Prop := ∀ {W : Footprint} {sX : IsaWitness.Std.State}, DispPt W sX → SysGen.ReadOpen W sX

theorem readCasesPt_of_open (h : ReadOpenPt) : ReadCasesPt := fun P =>
  SysGen.readCases_of_ctx (SysGen.sysRegCtx_of_gapCtx P.gap P.fp P.wd P.a64 P.spm) (h P)

/-- The land interface from the open handlers, the open read cases and the write half. -/
theorem sysRegDispatchClosedPt_of_readOpen (hRoots : OpenRootsPt) (hO : ReadOpenPt) (hW : WriteCaseOK) :
    SysRegDispatchClosedPt :=
  sysRegDispatchClosedPt_of_readCases hRoots (readCasesPt_of_open hO) hW

end

end IsaWitness.Std.Cycle.Proof
