/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.MachineContrast
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.MachineHyp
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.MachineMirror
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.MachineReading
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.ExampleState
/-! N-W1 for C2 (boss D2471/D2472, C3-OPEN row N-W1): a **State-level joint witness** for the warm
allocator summary. One concrete Sail `State` (`Alloc.Machine.stA`, linecert-fam) meets every part
of `Hyp (summary Unit bE)` at once: entry PC, `PreAt Warm`, EL0, `EntryFetch`, `(chosen bE s).Ok`
and `RetOk`, `Inv (chosen bE s) s 0 s`, `LineCert.Ready`, `QuietPend` and the return address
outside the trace region. `bE` is `Example.e`'s load base.

**Scope label (boss D2473): "Hyp satisfiable, NOT deployment-realistic (TBI0=1 on GB10)".**
`stA` clears `TCR_EL2.TBI0`. Under the measured profile (TBI0 = 1) the tagged twin of a footprint
VA reaches the same PA, so `KitMem.WriteNoAlias` (and so `Inv.wna`) cannot hold. This witness
therefore shows `Hyp` is satisfiable. It does NOT count as T3 instance realism (D2464 R2) until
the tag-aware frame (D2473(3), concurrency) lands. -/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open IsaWitness.Release.Export.SveV1Closed IsaWitness.Release.Export.CalleeSummary
namespace IsaWitness.Release.Export.CalleeSummary.Alloc.StateWit
open IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Machine
set_option autoImplicit false

/-- The D2473 scope label carried by this witness. -/
def scopeLabel : String := "Hyp satisfiable, NOT deployment-realistic (TBI0=1 on GB10)"

attribute [local instance] missingSysValid in
set_option maxRecDepth 20000 in
/-- **`Hyp` at the concrete entry state `stA`** (label: `scopeLabel`). -/
theorem hyp_stA {real : Type} [SailReal real] [SailReal.Laws real] :
    Hyp I0 rfl real invF (summary Unit Example.bE) stA := by
  apply hyp
  refine Example.pre ⟨gpr, sp, tls, readingView, ?_⟩ ⟨?_, code, ?_, wna, ?_, ?_, fgt, ?_⟩
    mirrors el entryFetch
  · exact fun r hr i hi => (loadView r hr i hi).symm
  · rw [reset]; exact fun _ _ => rfl
  · rw [reset]; exact readDescDisjoint
  · rw [reset]; exact fun r hr i hi => (data r (List.mem_append_right _ hr) i hi).2.2.1
  · rw [reset]; exact fun r hr i hi => (data r (List.mem_append_left _ hr) i hi).2.2.2
  · rw [reset]; exact tls

attribute [local instance] missingSysValid in
/-- **N-W1 (C2 Alloc): `Hyp (summary Unit bE)` is satisfiable** (label: `scopeLabel`). -/
theorem hypWit {real : Type} [SailReal real] [SailReal.Laws real] :
    ∃ s, Hyp I0 rfl real invF (summary Unit Example.bE) s :=
  ⟨stA, hyp_stA⟩

end IsaWitness.Release.Export.CalleeSummary.Alloc.StateWit
