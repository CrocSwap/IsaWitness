/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Std.Cycle.Proof.S3PartTakenBoundClosed
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.ReadOpenInst

/-!
# DISPRES W11 (D351): the land theorem with c0/c7_op2 and c13_op3 plugged

`s3_partTaken_bound_closed` at `hReadOpen := readOpenPt_of_open1 hOpen1` (burn-5 ReadOpenInst). The dispRes residual is
exactly `ReadOpen1Pt`: the two read cases `c9_op3` and `c14_op3`. New file only.
-/

open IsaWitness.Std IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **The land theorem** (D351): binders `hMNS hHeavy hSlow dcRes hOpen1`. -/
theorem s3_partTaken_bound_open1 :
    type_of% (fun (hMNS : CallNoSee.ModelCallsNoSee) (hHeavy : S3HeavySeeFree.HeavyFormsSeeFree)
        (hSlow : S3CensusSlow.CensusSlow) (dcRes : DcLeavesRes) (hOpen1 : ReadOpen1Pt) =>
      s3_partTaken_bound_closed hMNS hHeavy hSlow dcRes (readOpenPt_of_open1 hOpen1)) :=
  fun hMNS hHeavy hSlow dcRes hOpen1 => s3_partTaken_bound_closed hMNS hHeavy hSlow dcRes (readOpenPt_of_open1 hOpen1)

end

end IsaWitness.Std.Cycle.Proof
