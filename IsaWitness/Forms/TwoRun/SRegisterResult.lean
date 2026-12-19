/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.SAluShift

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Std (Loc Footprint Form FormData State UserReady Prog)
open IsaWitness.ModelIface LdstKit Regime BtiStep
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
set_option autoImplicit false
variable [A : Facts] {er : Event → Event}

/-- Pair a decoder whose instruction either rejects fixed fields or performs a
framed register update. The value written need not agree across the two runs. -/
theorem sregisterResult_decode_pair {f : Form} (d : FormData f) (hl : d.lawful = false)
    (hstep : d.Step) (E : BtiStep.ExecSpec d.Fields) (pre : List Nat)
    (hc : d.cases = BtiStep.cases E f.seeIndex pre)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hocc : SInvOccIndep sinv)
    (hsinvSee : ∀ s, sinv s → sinv { s with regs := Register.SEE.set f.seeIndex s.regs })
    (real : Type) [SailReal real] (x : d.Fields) (fp : Footprint) (g : Regs → Regs)
    (hfr : fp.Frames g)
    (hmiss : ∀ w ∈ fp, ∀ l ∈ BtiStep.btiReads, w.overlaps l = false)
    (hexec : E.prog x = Prog.raise (fun _ => exception.Error_Undefined ()) ∨
      ∃ ks, E.prog x = BtiStep.bumps ks (Prog.setRegs (fun _ => g) fp .done))
    (hw : ∀ s, sinv s → sinv { s with regs := g s.regs })
    (pc : Int) {s s' : State} (hu : UserReady f s) (hu' : UserReady f s')
    (hs : SLow ⟨aluLab pub pubMem, sinv⟩ s s') :
    SPairAt er ⟨aluLab pub pubMem, sinv⟩
      ((⟨aluLab pub pubMem, sinv⟩ : SLab).drop fp) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (d.encode x)) s s' := by
  refine sdecode_pair d hl hstep (fun s hu => hc ▸ BtiStep.covers f E f.seeIndex pre s hu)
    (fun c hm s t h => (hc ▸ btiCases_ctx E f.seeIndex pre hf) c hm s t h.1)
    real x ?_ pc hu hu' hs
  rw [hc]
  intro c hm
  refine spair_btiCases (er := er) (S := ⟨aluLab pub pubMem, sinv⟩)
    (Se := ⟨aluLab pub pubMem, sinv⟩)
    (S' := (⟨aluLab pub pubMem, sinv⟩ : SLab).drop fp) E f.seeIndex pre hocc
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => noBti_frames (BtiStep.see_frames _) see_misses_bti h)
    hsinvSee (fun _ h => h) x ?_ c hm real
  rcases hexec with h | ⟨ks, h⟩
  · rw [h]
    exact spair_raise_const (SLab.Le.refl _)
  · rw [h]
    exact spair_bumps hocc ks (spair_setRegs_taint hfr (fun _ h => noBti_frames hfr hmiss h) hw)

end IsaWitness.Forms.TwoRun
