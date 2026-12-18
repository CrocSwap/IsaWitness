/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.TlsStatic
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Static0
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Static1
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Static2
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Static3
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Static4
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Static5

@[expose] public section
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Release.Export

/-- Every word through the warm return is in scope, including the thread-pointer read. -/
theorem warm_static (k : Nat) (hk : k < warmLen) : LineCert.WordStatic (word k) := by
  rcases k with _ | k
  · exact static_0
  rcases k with _ | k
  · exact static_1
  rcases k with _ | k
  · exact static_2
  rcases k with _ | k
  · exact static_3
  rcases k with _ | k
  · exact static_4
  rcases k with _ | k
  · exact static_5
  rcases k with _ | k
  · exact static_6
  rcases k with _ | k
  · exact static_7
  rcases k with _ | k
  · exact static_8
  rcases k with _ | k
  · exact static_9
  rcases k with _ | k
  · exact static_10
  rcases k with _ | k
  · exact static_11
  rcases k with _ | k
  · exact static_12
  rcases k with _ | k
  · exact static_13
  rcases k with _ | k
  · exact static_14
  rcases k with _ | k
  · exact static_15
  rcases k with _ | k
  · exact static_16
  rcases k with _ | k
  · exact static_17
  rcases k with _ | k
  · exact static_18
  rcases k with _ | k
  · exact static_19
  rcases k with _ | k
  · exact static_20
  rcases k with _ | k
  · exact static_21
  rcases k with _ | k
  · exact static_22
  rcases k with _ | k
  · exact static_23
  rcases k with _ | k
  · exact static_24
  rcases k with _ | k
  · exact static_25
  rcases k with _ | k
  · exact static_26
  unfold warmLen at hk; omega

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
