/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.WriteReadyView
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.Leak.Flat.FlatCore

/-! If the data pages of user programs are backed by ordinary memory (`DataMemoryBacked`; the kernel
has to see to that), then an address that a user program may write leads to such memory, and the
program may read it at the same place. Nothing is said about which instruction writes, or that a
write happens. -/

@[expose] public noncomputable section
namespace IsaWitness.Release.Export.UserWriteBacked
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
open IsaWitness.Release.Export.WriteReadyView
set_option autoImplicit false

/-- `pa`: the place in memory where a user read of `va` goes. It lies on a page that
user programs may write, and is backed by ordinary memory. -/
theorem backed_of_write [IsaWitness.ModelIface.Step.StepFacts] {s : State} {va : BitVec 64}
    (hb : DataMemoryBacked s) (hw : (el0Write? s va).isSome) :
    ∃ pa, el0ReadPA? s va = some pa ∧ OkWritePage s pa ∧ BackedRam s pa := by
  obtain ⟨c, pa, u, cfg, -, ok⟩ := writeAt_of_view hw
  obtain ⟨u', rd⟩ := Leak.FlatCore.okResult_write_read _ _ _ _ _ _ ok
  obtain ⟨alt, mem, a, g, p, out⟩ := okResult_alt' ok
  refine ⟨pa, by simp [el0ReadPA?, cfg, rd],
    ⟨va, c, ⟨false, false, true, true⟩, cfg, rfl, alt, mem, pa, a, g, p, out, rfl⟩, ?_⟩
  have page := (hb.pageBacked va c cfg ⟨false, false, true, true⟩ rfl alt mem pa a g p out).2
    (pa % 4096) (by omega)
  rwa [show pageBase pa + pa % 4096 = pa by unfold pageBase; omega] at page

end IsaWitness.Release.Export.UserWriteBacked
end
