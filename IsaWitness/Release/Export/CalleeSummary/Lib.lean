/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.CalleeSummary.Alloc.Spec
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.ChosenView
public import IsaWitness.Release.TwoRun.CalleeSummary.Bridge
public import IsaWitness.Release.TwoRun.CalleeSummary.ByteMap
public import IsaWitness.Release.Export.CalleeSummary.DecRef.Spec
public import IsaWitness.Release.Export.CalleeSummary.Defs
public import IsaWitness.Release.TwoRun.CalleeSummary.HeapAt
public import IsaWitness.Release.Export.CalleeSummary.Push.Spec
public import IsaWitness.Release.TwoRun.CalleeSummary.Rep.Allocation
public import IsaWitness.Release.TwoRun.CalleeSummary.Rep.Base
public import IsaWitness.Release.TwoRun.CalleeSummary.Rep.CountFrame
public import IsaWitness.Release.TwoRun.CalleeSummary.Rep.ExtentFrame
public import IsaWitness.Release.TwoRun.CalleeSummary.Rep.FootprintRootFrame
public import IsaWitness.Release.TwoRun.CalleeSummary.Rep.FootprintRoots
public import IsaWitness.Release.TwoRun.CalleeSummary.Rep.FootprintStore
public import IsaWitness.Release.TwoRun.CalleeSummary.Rep.HeaderWord
public import IsaWitness.Release.TwoRun.CalleeSummary.Rep.Heap
public import IsaWitness.Release.TwoRun.CalleeSummary.Rep.MemoryFrame
public import IsaWitness.Release.TwoRun.CalleeSummary.Rep.MemoryTransport
public import IsaWitness.Release.TwoRun.CalleeSummary.Rep.Object
public import IsaWitness.Release.TwoRun.CalleeSummary.Rep.RCSpec
public import IsaWitness.Release.TwoRun.CalleeSummary.Rep.RootCredits
public import IsaWitness.Release.TwoRun.CalleeSummary.Rep.SArray
public import IsaWitness.Release.TwoRun.CalleeSummary.Rep.SArrayBeginUpdate
public import IsaWitness.Release.TwoRun.CalleeSummary.Rep.SArrayByteArray
public import IsaWitness.Release.TwoRun.CalleeSummary.Rep.SArrayCommitRaw
public import IsaWitness.Release.TwoRun.CalleeSummary.Rep.SArrayMemoryFrame
public import IsaWitness.Release.TwoRun.CalleeSummary.Rep.SArrayMemoryTransport
public import IsaWitness.Release.TwoRun.CalleeSummary.Rep.SArrayStoreFrame
public import IsaWitness.Release.TwoRun.CalleeSummary.Rep.STHeap
public import IsaWitness.Release.TwoRun.CalleeSummary.Rep.Separation
public import IsaWitness.Release.TwoRun.CalleeSummary.Rep.StoreEffect
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.Branch
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.Bytes
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.CodeImage
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.Common
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.CycleHop
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.FetchLocal
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.Load
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.LoadR
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.LdrRegOff
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.Mrs
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.MrsCycle
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.NextCode
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.PairCycle
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.PairKeep
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.Quiet
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.Reg
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.StView
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.Store
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.StoreF
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.UFrame
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.WriteKeep
public import IsaWitness.Release.TwoRun.CalleeSummary.Trace
public import IsaWitness.Release.TwoRun.CalleeSummary.TraceRun
/-!
# `Release.Export.CalleeSummary.Lib`: the callee-summary library (D2309)

The Export entry point of the callee-summary interface and its proof library. The interface is in
`Release.Export.CalleeSummary`: `Defs`, and the `Push`/`Alloc`/`DecRef` `Spec`s (entries, guards,
posts, named OPEN slow paths). The library (heap relations, trace runner, step lemmas) is in
`Release.TwoRun.CalleeSummary` (namespace `IsaWitness.Release.TwoRun.CalleeSummary`).
No declarations.
-/
