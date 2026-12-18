/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Trajectory
public import IsaWitness.Release.Export.CalleeSummary.Alloc.Spec
/-! The five values loaded before the epilogue as functions of the entry byte map. -/
@[expose] public section
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Release.Export.CalleeSummary.Alloc Rep

def reading (M : Mach) (sp tls : BitVec 64) (V : BitVec 64 → Option (BitVec 8))
    (lb : BitVec 64) : Ent :=
  let p := page M tls
  let b := readLE M.mem (p + 8#64) 8
  ⟨M.gpr, sp, tls, threadPair M tls, p, b, (if b = 0#64 then 0#64 else readLE M.mem b 8),
    readLE M.mem (p + 16#64) 4, V, lb⟩

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
