/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.CalleeSummary.DecRef.StateWit
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.MachineContrast
/-! N-W1 for C3 at the measured TBI setting (D2473(3), reviewer-2 (1)): `Hyp (summary Unit B)`
holds at `DecRef.Machine.tagged`. That state has the W11 `TCR_EL2` with TBI0 = 1, as on GB10.
`WriteNoAlias` is the tag-aware form (conc/tbi-frame), proved by `TreeInverse.noAliasTagged`.
RAM, the table tree and the Example heap are model instances. This witness COUNTS AS T3 for C3
(boss D2498, Doug; landed with the tag-aware frame on main 34ac83006). It covers the Local path
only (C3-OPEN W-Cover): it does not cover Retire or Remote, and a citing claim must restrict its
runs to the Local path and bring its own ladder evidence. `contrast` is the D2157 contrast at
C3's own header store: there, `WriteNoAlias` holds and `WriteNoAliasX` fails on this machine. -/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Release.Export.SveV1Closed IsaWitness.Release.Export.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary.Alloc (invF)
namespace IsaWitness.Release.Export.CalleeSummary.DecRef.StateWitT
open IsaWitness.Release.TwoRun.CalleeSummary.DecRef
open IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
attribute [local instance] missingSysValid

/-- **C3 `Hyp` at TBI0 = 1**: the Local dec-ref summary's hypothesis holds at the tagged
machine, whose `TCR_EL2.TBI0` is 1. -/
theorem taggedWitness {real : Type} [SailReal real] [SailReal.Laws real] :
    Hyp I0 rfl real invF (summary Unit Example.B) tagged ∧
    ArmFull.Functions._get_TCR_EL2_Type_TBI0 (ArmFull.Register.TCR_EL2.get tagged.regs) =
      1#1 := by
  refine ⟨hyp ?_, tbi0⟩
  refine Example.pre ⟨gpr, sp, tls, readingView, ?_⟩
    ⟨?_, codeDec, codeMf, ?_, wnaTagged, ?_, ?_, fgt, ?_⟩ mirrors el entryFetch
  · exact fun r hr i hi => (loadView r hr i hi).symm
  · rw [reset]; exact fun _ _ => rfl
  · rw [reset]; exact readDescDisjoint
  · rw [reset]; exact fun r hr i hi => (data r (List.mem_append_right _ hr) i hi).2.2.1
  · rw [reset]; exact fun r hr i hi => (data r (List.mem_append_left _ hr) i hi).2.2.2
  · rw [reset]; exact tls

/-- **N-W1 (C3) at TBI0 = 1**: `Hyp (summary Unit B)` is satisfiable on the measured profile. -/
theorem hypWitT {real : Type} [SailReal real] [SailReal.Laws real] :
    ∃ s, Hyp I0 rfl real invF (summary Unit Example.B) s ∧
      ArmFull.Functions._get_TCR_EL2_Type_TBI0 (ArmFull.Register.TCR_EL2.get s.regs) = 1#1 :=
  ⟨tagged, taggedWitness⟩

/-- **D2157 contrast (C3)**. At `tagged`, the store `(B2, 8)` has a mapped tagged twin with the
same PA. The tag-aware `WriteNoAlias` holds and the exact `WriteNoAliasX` fails. -/
theorem contrast :
    (Example.B2, 8) ∈ Example.e.stores ∧
    el0ReadPA? tagged Example.B2 = some 0x23040 ∧
    el0ReadPA? tagged 0x0100000000100040#64 = some 0x23040 ∧
    IsaWitness.Release.Export.KitMem.WriteNoAlias tagged Example.B2 8 ∧
    ¬ IsaWitness.Release.Export.KitMem.WriteNoAliasX tagged Example.B2 8 :=
  ⟨taggedTwin.1, taggedTwin.2.2.2.1, taggedTwin.2.2.2.2, aliasContrast⟩

end IsaWitness.Release.Export.CalleeSummary.DecRef.StateWitT
