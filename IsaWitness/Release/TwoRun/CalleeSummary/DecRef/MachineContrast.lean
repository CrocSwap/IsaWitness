/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.MachineAlias
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.MachineContrast
/-! D2157 contrast at C3's own store (reviewer-2 OPEN-2). On the TBI0 = 1 machine `tagged`, the
target header store `[a] := head` (`(B2, 8)`, step 34) has a mapped tagged twin
`0x0100000000100040` that reads the same physical byte. The tag-aware `WriteNoAlias` holds there
(`wnaTagged`), and the exact-address `WriteNoAliasX` fails. So C3's store clause is exercised
with a live alias. It does not hold merely because no alias is mapped. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Machine
open IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Release.Export.KitMem
set_option autoImplicit false
set_option maxRecDepth 20000

theorem taggedTwin :
    (Example.B2, 8) ∈ Example.e.stores ∧
    (cfgAt tagged Example.B2).any (fun c => c.tbi) ∧
    (el0Write? tagged Example.B2).any (fun p => p.1 == 0x23040) ∧
    el0ReadPA? tagged Example.B2 = some 0x23040 ∧
    el0ReadPA? tagged 0x0100000000100040#64 = some 0x23040 := by
  have hm : memOf tagged = b := mem
  unfold el0Write? el0ReadPA?
  rw [hm]
  decide +kernel

theorem old_noAlias_false : ¬ WriteNoAliasX tagged Example.B2 8 :=
  IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Machine.noExactFrame (j := 0)
    (twin := 0x0100000000100040#64) (by decide) (by decide) (by decide) (by decide)
    taggedTwin.2.2.2.1 taggedTwin.2.2.2.2

/-- D2157 at C3. One C3 store on the same TBI-enabled machine distinguishes the two frames. -/
theorem aliasContrast :
    WriteNoAlias tagged Example.B2 8 ∧ ¬ WriteNoAliasX tagged Example.B2 8 := by
  have h := wnaTagged _ taggedTwin.1
  rw [reset] at h
  exact ⟨h, old_noAlias_false⟩

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Machine
