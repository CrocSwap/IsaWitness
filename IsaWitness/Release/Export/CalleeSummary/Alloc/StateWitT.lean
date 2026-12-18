/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.CalleeSummary.Alloc.StateWit
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.MachineContrast
/-! N-W1 (D2474). C2 warm allocation with the measured TBI0 setting.
The table tree and Example heap are generated. The tag-aware frame is subject
to the D2473(3) landing decision. The older StateWit scope label applies to stA. -/
public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Release.Export.SveV1Closed IsaWitness.Release.Export.CalleeSummary
namespace IsaWitness.Release.Export.CalleeSummary.Alloc.StateWitT
open IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
attribute [local instance] missingSysValid

/-- T3 candidate for the tag-aware KitMem frame (D2473(3), pending approval for
landing). W11 supplies TCR_EL2 with measured TBI0=1. RAM, the table tree and Example
data are model instances. The two reads reach the same PA. The old exact-address
WriteNoAliasX fails at that very store. -/
theorem taggedWitness {real : Type} [SailReal real] [SailReal.Laws real] :
    Hyp I0 rfl real invF (summary Unit Example.bE) tagged ∧
    ArmFull.Functions._get_TCR_EL2_Type_TBI0 (ArmFull.Register.TCR_EL2.get tagged.regs) =
      1#1 ∧
    (cfgAt tagged Example.B1).any (fun c => c.tbi) ∧
    (Example.B1, 8) ∈ Example.e.stores ∧
    (el0Write? tagged Example.B1).any (fun p => p.1 == 0x22000) ∧
    el0ReadPA? tagged Example.B1 = some 0x22000 ∧
    el0ReadPA? tagged 0x0100000000100000#64 = some 0x22000 ∧
    IsaWitness.Release.Export.KitMem.WriteNoAlias tagged Example.B1 8 ∧
    ¬ IsaWitness.Release.Export.KitMem.WriteNoAliasX tagged Example.B1 8 := by
  obtain ⟨store, cfg, wr, plain, twin⟩ := taggedTwin
  refine ⟨hyp ?_, tbi0, cfg, store, wr, plain, twin, aliasContrast⟩
  refine Example.pre ⟨gpr, sp, tls, readingView, ?_⟩ ⟨?_, code, ?_, wnaTagged, ?_, ?_, fgt, ?_⟩
    mirrors el entryFetch
  · exact fun r hr i hi => (loadView r hr i hi).symm
  · rw [reset]; exact fun _ _ => rfl
  · rw [reset]; exact readDescDisjoint
  · rw [reset]; exact fun r hr i hi => (data r (List.mem_append_right _ hr) i hi).2.2.1
  · rw [reset]; exact fun r hr i hi => (data r (List.mem_append_left _ hr) i hi).2.2.2
  · rw [reset]; exact tls

end IsaWitness.Release.Export.CalleeSummary.Alloc.StateWitT
