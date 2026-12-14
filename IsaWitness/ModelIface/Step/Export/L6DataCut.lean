/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.L6DataTrace.CoupleReadP
public import IsaWitness.ModelIface.Step.Leak.Internal.L6DataTrace.CoupledDoneV3
public import IsaWitness.ModelIface.Step.Leak.Internal.L6DataTrace.PairDoneV3
public import IsaWitness.ModelIface.Step.Leak.Internal.L6DataTrace.CycleNoSveJoin

/-!
# L4A read and cut results

The full read chain from Mem_read__2 to memRead_doneCutV3 and ReadOpen.coupleReadP
depends on TypedMem.ReadOpen. Its fields list the unresolved model facts with v10 locations.
Pair composition and the call-level V3 lifts are independent of ReadOpen.
-/
