/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleEnd
import IsaWitness.Release.Export.SveV1.Step

/-!
# `Release.TwoRun.CycleEndOcc`: `QuietChoicePair` for the cycle end, discharged (C6 2a.4b)

`userEnd_quietChoicePair_discharged` proves `QuietChoicePair S userEnd`. The draw-count half
(`choiceOcc` equal after `SSAdvance`) is a theorem, by the reads-frame bridge
(`ModelIface.Step.TwoRun.userEnd_choice_agree`): its public-side conditions are
`ssReads ⊆ pub` (`SSAdvance`'s reads: the regime registers, `PSTATE.EL`/`nRW`/`SS` and the
debug configuration, not `NZCV`) and `ShouldAdvanceSS ∈ pub` (both runs take the same
branch). The `S.sinv` half is
the caller's state-invariant obligation, not a model premise: `hsinv`, invariance under the
`userEnd` effect (`endCoreFn` on the registers, memory/tags/events/`choiceState` kept).
`userEnd_spair_discharged` is `userEnd_spair` with that premise removed. Not a CT0 claim.
-/

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.TwoRun (endCoreFn endFp endReads endCore_frames endCore_agree
  nonOcc userEnd_run userEnd_choice_agree ssReads)
set_option autoImplicit false

/-- `QuietChoicePair` for the cycle end. -/
theorem userEnd_quietChoicePair_discharged [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    {S : SLab}
    (hready : ∀ s, S.sinv s → StepInt.CycleEpilogueReady s)
    (hreads : ∀ l ∈ endReads, l ∈ S.lab.pub)
    (hfp : ∀ l ∈ S.lab.pub, l ∈ endFp ∨ ∀ w ∈ endFp, w.overlaps l = false)
    (hinvE : ∀ r, S.lab.inv r → S.lab.inv (endCoreFn r))
    (hen : ∀ l ∈ ssReads, l ∈ S.lab.pub)
    (hss : Loc.field .ShouldAdvanceSS ∈ S.lab.pub)
    (hsinv : ∀ s t : State, S.sinv s → t.regs = endCoreFn s.regs → nonOcc t = nonOcc s →
      S.sinv t) :
    QuietChoicePair S (StepInt.userEnd : SailM Unit) := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  intro s s' t t' a b h ht ht'
  cases a; cases b
  have L0 := IsaWitness.Forms.TwoRun.low_setRegs_pub (L := S.lab) (M := S.lab)
    (g := fun _ r => endCoreFn r) (g' := fun _ r => endCoreFn r)
    (fun _ => endCore_frames) (fun _ => endCore_frames)
    (fun a b hl => endCore_agree (fun l hl2 => hl.regs l (hreads l hl2)))
    (fun l hl => (hfp l hl).imp id (fun hw => ⟨hl, hw⟩)) (fun _ h => h)
    (fun _ h => hinvE _ h) (fun _ h => hinvE _ h) s s' h.1
  have hreg : Agree ssReads (endCoreFn s.regs)
      (endCoreFn s'.regs) := fun l hl => L0.regs l (hen l hl)
  have hSS : s.regs.ShouldAdvanceSS = s'.regs.ShouldAdvanceSS :=
    @congrArg Regs Bool ((Loc.field .ShouldAdvanceSS).copy s.regs s'.regs) s'.regs
      Regs.ShouldAdvanceSS (h.1.regs _ hss)
  obtain ⟨-, ho⟩ := userEnd_choice_agree (hready s h.2.1) (hready s' h.2.2) hSS hreg
    h.1.choice h.1.occ ht ht'
  obtain ⟨u, hu, hr, hn⟩ := userEnd_run s (hready s h.2.1)
  obtain ⟨u', hu', hr', hn'⟩ := userEnd_run s' (hready s' h.2.2)
  rw [ht] at hu
  rw [ht'] at hu'
  cases hu
  cases hu'
  exact ⟨ho, hsinv s t h.2.1 hr hn, hsinv s' t' h.2.2 hr' hn'⟩

/-- The cycle end pairs with itself, `QuietChoicePair` discharged. -/
theorem userEnd_spair_discharged [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    {er : Event → Event} {S Se : SLab}
    (hready : ∀ s, S.sinv s → StepInt.CycleEpilogueReady s)
    (hreads : ∀ l ∈ endReads, l ∈ S.lab.pub)
    (hfp : ∀ l ∈ S.lab.pub, l ∈ endFp ∨ ∀ w ∈ endFp, w.overlaps l = false)
    (hinvE : ∀ r, S.lab.inv r → S.lab.inv (endCoreFn r))
    (hen : ∀ l ∈ ssReads, l ∈ S.lab.pub)
    (hss : Loc.field .ShouldAdvanceSS ∈ S.lab.pub)
    (hsinv : ∀ s t : State, S.sinv s → t.regs = endCoreFn s.regs → nonOcc t = nonOcc s →
      S.sinv t) :
    SPairM er S Se S Eq StepInt.userEnd StepInt.userEnd :=
  userEnd_spair hready hreads hfp hinvE
    (userEnd_quietChoicePair_discharged hready hreads hfp hinvE hen hss hsinv)

end IsaWitness.Release.TwoRun
