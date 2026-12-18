/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.MachineHyp
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.MachineMirror
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.MachineReading
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.ExampleState
/-! N-W1 for C3 (boss D2473, C3-OPEN row N-W1): a **State-level joint witness** for the Local
`lean_dec_ref_cold` summary. One concrete Sail `State` (`DecRef.Machine.stA`, from linecert-fam's
`gen_alloc_machine.py` with both code images) meets every part of `Hyp (summary Unit B)` at once:
- the entry PC;
- `PreAt (B + mapSlot) Local` on `Example.geom`, mirrored;
- EL0 and `EntryFetch`;
- `(chosen B s).Ok` and `RetOk`;
- `Inv (chosen B s) s 0 s`, including both code images;
- `LineCert.Ready`, `QuietPend`, and the return address outside the trace region.
`B = 0xaaaad5a40000` (PIE-like) is `Example.e`'s load base.
**Scope label (boss D2473): "Hyp satisfiable, NOT deployment-realistic (TBI0=1 on GB10)".**
`stA` clears `TCR_EL2.TBI0`, so this witness shows only that `Hyp` is satisfiable. Since the
tag-aware frame landed (D2473(3), 34ac83006), `KitMem.WriteNoAlias` holds under TBI0 = 1 as well;
only the exact `WriteNoAliasX` fails there. The deployment-realistic witness is
`StateWitT.hypWitT` (TBI0 = 1, same base) with the D2157 contrast `StateWitT.contrast`. -/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open IsaWitness.Release.Export.SveV1Closed IsaWitness.Release.Export.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary.Alloc (invF)
namespace IsaWitness.Release.Export.CalleeSummary.DecRef.StateWit
open IsaWitness.Release.TwoRun.CalleeSummary.DecRef
open IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Machine
set_option autoImplicit false

/-- The D2473 scope label carried by this witness. -/
def scopeLabel : String := "Hyp satisfiable, NOT deployment-realistic (TBI0=1 on GB10)"

attribute [local instance] missingSysValid in
set_option maxRecDepth 20000 in
/-- **`Hyp` at the concrete entry state `stA`** (label: `scopeLabel`). -/
theorem hyp_stA {real : Type} [SailReal real] [SailReal.Laws real] :
    Hyp I0 rfl real invF (summary Unit Example.B) stA := by
  apply hyp
  refine Example.pre ⟨gpr, sp, tls, readingView, ?_⟩
    ⟨?_, codeDec, codeMf, ?_, wna, ?_, ?_, fgt, ?_⟩ mirrors el entryFetch
  · exact fun r hr i hi => (loadView r hr i hi).symm
  · rw [reset]; exact fun _ _ => rfl
  · rw [reset]; exact readDescDisjoint
  · rw [reset]; exact fun r hr i hi => (data r (List.mem_append_right _ hr) i hi).2.2.1
  · rw [reset]; exact fun r hr i hi => (data r (List.mem_append_left _ hr) i hi).2.2.2
  · rw [reset]; exact tls

attribute [local instance] missingSysValid in
/-- **N-W1 (C3 DecRef Local): `Hyp (summary Unit B)` is satisfiable** (label: `scopeLabel`). -/
theorem hypWit {real : Type} [SailReal real] [SailReal.Laws real] :
    ∃ s, Hyp I0 rfl real invF (summary Unit Example.B) s :=
  ⟨stA, hyp_stA⟩

end IsaWitness.Release.Export.CalleeSummary.DecRef.StateWit
