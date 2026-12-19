/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.StorePrefix

public section
namespace IsaWitness.Release.TwoRun.Store
open IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Std (FormData Ctx Atom Prog Form State Undef UserReady btiFault featureAt)
open IsaWitness.Forms.TwoRun IsaWitness.ModelIface LdstKit
set_option autoImplicit false
noncomputable section

private theorem runBumps (ks : List Nat) (p : Prog) (s : State) :
    (BtiStep.bumps ks p).run s = p.run (advance ks s) := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih =>
    change (Prog.bump k (BtiStep.bumps ks p)).run s = _
    rw [bumpRun, ih]
    rfl

theorem decodeWithBumps (ks : List Nat) {f : Form} (d : FormData f) (D : Bool → d.Fields → Prog)
    (hc : d.cases = EodCases.cases D f.seeIndex ks) (hl : d.lawful = false) (step : d.Step)
    (real : Type) [SailReal real] (x : d.Fields) (pc : Int) (s : State) (hu : UserReady f s) :
    (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s =
      (D (featureAt s.regs .FEAT_BTI) x).run (advance ks (seen f s)) := by
  let b := featureAt s.regs .FEAT_BTI
  let c := EodCases.caseB D f.seeIndex ks b
  have hcm : c ∈ d.cases := by
    rw [hc]
    cases hb : b <;> simp [c, EodCases.cases, hb]
  have hctx : c.ctx.Holds s.regs := by
    simp [c, EodCases.caseB, Ctx.Holds, Atom.holds, b]
  simp only [FormData.Step, hl, Bool.false_eq_true, ↓reduceIte] at step
  exact (step c hcm real x pc s hu hctx).trans (runBumps ks (D b x) (seen f s))

theorem decode {f : Form} (d : FormData f) (D : Bool → d.Fields → Prog)
    (hc : d.cases = EodCases.cases D f.seeIndex []) (hl : d.lawful = false) (step : d.Step)
    (real : Type) [SailReal real] (x : d.Fields) (pc : Int) (s : State) (hu : UserReady f s) :
    (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s =
      (D (featureAt s.regs .FEAT_BTI) x).run (seen f s) :=
  decodeWithBumps [] d D hc hl step real x pc s hu
end
end IsaWitness.Release.TwoRun.Store
