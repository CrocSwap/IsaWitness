/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.CoupleReadP
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.CoupledDoneV3
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.PairDoneV3
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.CycleNoSveJoin

/-!
# L4A read and cut results

ReadContract.memRead_doneCutV3 and ReadContract.coupleReadP share a separation predicate.
Release supplies ReadOpenV2.corrected for the read-address version. The ReadOpen wrappers
retain the legacy write-address premise for compatibility.
-/
