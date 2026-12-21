/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.OrderedCutCall.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.CutCoupled
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.OrderedCutV3Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.ReadContract.Defs
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.CoupleReadP
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.CoupledDoneV3
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.PairDoneV3
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.CycleNoSveJoin

/-!
# L4A read and cut results

ReadContract.memRead_doneCutV3 and ReadContract.coupleReadP share a separation predicate.
Release supplies ReadOpenV2.corrected for the read-address version. The ReadOpen wrappers
retain the legacy write-address premise for compatibility.
-/
