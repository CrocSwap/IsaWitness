/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Std.Cycle.Proof.S3PartTakenBoundRootsReads
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.OpenRootsClosed

/-!
# DISPRES W11: the land theorem with roots and write side closed

`s3_partTaken_bound_of_rootsReads` at `hRoots := openRootsPt_closed` (lane-c D346: all 63 open handler roots, no
premises). The dispRes residual is `ReadCasesPt` alone. New file only.
-/

open IsaWitness.Std IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **The land theorem candidate** (W11): binders `hMNS hHeavy hSlow dcRes hRC`. -/
theorem s3_partTaken_bound_of_reads :
    type_of% (fun (hMNS : CallNoSee.ModelCallsNoSee) (hHeavy : S3HeavySeeFree.HeavyFormsSeeFree)
        (hSlow : S3CensusSlow.CensusSlow) (dcRes : DcLeavesRes) (hRC : ReadCasesPt) =>
      s3_partTaken_bound_of_rootsReads hMNS hHeavy hSlow dcRes openRootsPt_closed hRC) :=
  fun hMNS hHeavy hSlow dcRes hRC => s3_partTaken_bound_of_rootsReads hMNS hHeavy hSlow dcRes openRootsPt_closed hRC

end

end IsaWitness.Std.Cycle.Proof
