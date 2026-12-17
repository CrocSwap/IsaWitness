/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Rep.AllocationTransition
public import IsaWitness.Release.TwoRun.CalleeSummary.Rep.PrivateFrame
/-! Heap transport for the private stack and TLS writes and the active-list allocation.
The producer must still derive the concrete byte effects and register frame from execution. -/
