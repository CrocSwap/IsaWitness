/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.System.Missing11Valid
public import IsaWitness.Cycle.Interface.S3.CensusDefs

/-! Census write-footprint facts (`s3DataLocs`) for the 11 `Missing11` System forms (D1009). -/

set_option autoImplicit false
namespace IsaWitness.Forms.System.Missing11
open IsaWitness.Std IsaWitness.Std.Cycle.Proof

private theorem see_sub_s3DataLocs : ∀ l ∈ ([Loc.bInt .SEE] : Footprint), l ∈ s3DataLocs := by
  decide

private theorem writes_mono {W1 W2 : Footprint} (hsub : ∀ l ∈ W1, l ∈ W2) {p : Prog}
    (hp : p.Writes W1) : p.Writes W2 := by
  induction hp with
  | done => exact .done
  | setRegs hfp _ ih => exact .setRegs (fun l hl => hsub l (hfp l hl)) ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose _ ih => exact .choose ih
  | test _ _ iht ihe => exact .test iht ihe
  | call _ ih => exact .call ih
  | raise => exact .raise

private theorem writes_s3 {f : Form} {d : FormData f}
    (hw : d.writes = [Loc.bInt .SEE]) (hv : StructuralValid d) :
    d.AllProgs (·.Writes s3DataLocs) :=
  fun c hc real _ x => writes_mono (hw ▸ see_sub_s3DataLocs) (hv.writes_ok c hc real x)

public section

theorem Dcps1.census_writes_ok : Dcps1.data.AllProgs (·.Writes s3DataLocs) :=
  writes_s3 rfl Dcps1.structural_ok
theorem Dcps2.census_writes_ok : Dcps2.data.AllProgs (·.Writes s3DataLocs) :=
  writes_s3 rfl Dcps2.structural_ok
theorem Dcps3.census_writes_ok : Dcps3.data.AllProgs (·.Writes s3DataLocs) :=
  writes_s3 rfl Dcps3.structural_ok
theorem Wfet.census_writes_ok : Wfet.data.AllProgs (·.Writes s3DataLocs) :=
  writes_s3 rfl Wfet.structural_ok
theorem Wfit.census_writes_ok : Wfit.data.AllProgs (·.Writes s3DataLocs) :=
  writes_s3 rfl Wfit.structural_ok
theorem Sys.census_writes_ok : Sys.data.AllProgs (·.Writes s3DataLocs) :=
  writes_s3 rfl Sys.structural_ok
theorem Sysl.census_writes_ok : Sysl.data.AllProgs (·.Writes s3DataLocs) :=
  writes_s3 rfl Sysl.structural_ok
theorem Sysp.census_writes_ok : Sysp.data.AllProgs (·.Writes s3DataLocs) :=
  writes_s3 rfl Sysp.structural_ok
theorem Mrs.census_writes_ok : Mrs.data.AllProgs (·.Writes s3DataLocs) :=
  writes_s3 rfl Mrs.structural_ok
theorem Msr.census_writes_ok : Msr.data.AllProgs (·.Writes s3DataLocs) :=
  writes_s3 rfl Msr.structural_ok
theorem MsrImmediate.census_writes_ok : MsrImmediate.data.AllProgs (·.Writes s3DataLocs) :=
  writes_s3 rfl MsrImmediate.structural_ok

end
end IsaWitness.Forms.System.Missing11
