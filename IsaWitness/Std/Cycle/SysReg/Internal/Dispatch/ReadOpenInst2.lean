/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.ReadOpenInst
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.R14Op3Closed

/-!
# DISPRES W2 read instantiation, increment 2

Additive over `ReadOpenInst`: `c14_op3` is filled by `readCase_crn14_op3`; the one case still open is `c9_op3`.
-/

open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

public section

/-- The W2 read case still open after increment 2. -/
structure ReadOpen2 (W : Footprint) (sX : State) : Prop where
  c9_op3 : ReadCase W sX 9 3

theorem readOpen1_of_open2 {W : Footprint} {sX : State} (ctx : SysRegCtx W sX) (o : ReadOpen2 W sX) :
    ReadOpen1 W sX where
  c9_op3 := o.c9_op3
  c14_op3 := readCase_crn14_op3 ctx

end

end IsaWitness.Std.Cycle.Proof.SysGen

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- The open W2 read case after increment 2, at every strong context. -/
abbrev ReadOpen2Pt : Prop := ∀ {W : Footprint} {sX : IsaWitness.Std.State}, DispPt W sX → SysGen.ReadOpen2 W sX

theorem readOpen1Pt_of_open2 (h : ReadOpen2Pt) : ReadOpen1Pt := fun P =>
  SysGen.readOpen1_of_open2 (SysGen.sysRegCtx_of_gapCtx P.gap P.fp P.wd P.a64 P.spm) (h P)

theorem readOpenPt_of_open2 (h : ReadOpen2Pt) : ReadOpenPt := readOpenPt_of_open1 (readOpen1Pt_of_open2 h)

end

end IsaWitness.Std.Cycle.Proof
