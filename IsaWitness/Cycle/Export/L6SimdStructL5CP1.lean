/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L5C.LateReturns
public import IsaWitness.Cycle.Proof.L6.L5C.QuietFormReturn
public import IsaWitness.Cycle.Proof.L6.L5C.ErrorQuietWrites
public import IsaWitness.Cycle.Proof.L6.L5C.ErrorOrderBridge
public import IsaWitness.Cycle.Proof.L6.L5C.EntryEsrSyndrome
public import IsaWitness.Cycle.Proof.L6.L5C.SeeProjectionCore
public import IsaWitness.Cycle.Proof.L6.L5C.MapReExportsL5C

/-!
# [X] L6 Lane L5C PR1 (`M3` A40) exports (D1126)

Exports `LateReturns`, `QuietFormReturn`, `ErrorQuietWrites`, `ErrorOrderBridge`,
`EntryEsrSyndrome`, `SeeProjectionCore`, and the 8 `MapReExportsL5C` re-exports.
-/

namespace IsaWitness.Export.L6SimdStructL5CP1
open IsaWitness.Cycle.Proof.L6.L5C
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.L6.L5C (
  prog_errorQuiet_of_viewQuietTS prog_errorQuiet_mono
  quietProg_return quietProg_no_error quietCase_return
  prog_errorQuiet_of_writes_calls prog_errorQuiet_setRegs_disj prog_errorQuiet_call_nonTerm
  errorQuiet_of_errorOrder errorQuiet_of_errorOrder_sub
  esrClass entryOffset_exact_of_ne_svc entryOffset_exact_of_no_svc
  entryOffset_ec24_exact entryOffset_ec0d_exact entryOffset_ec00_exact entryOffset_ec18_exact
  entryHostPC_svc_pc
  projRegs_set_see projRegs_bumpState projRegs_bumpsState
  A40EntryOffset A40EntryHostPC A40SvcHost A40ErrorOrder
  A40PartTakenTerm A40ProgReturns A40ProgErrorQuiet A40LaneTripleOutcome
)
end

end IsaWitness.Export.L6SimdStructL5CP1
