/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.ModelIface.Step.Interface.S3ReachEsb

/-!
# S3 V2 `esbRunR_callArgs` (D899)

Discharges `S3V2Top.Facts.esbRunR_callArgs` from `ModelIface.Step.S3ReachEsb.Facts`,
`s4_fetchInstr_stmt`, and the form-level `EsbFormOk canon` premise, with zero `ArmFull`
unfolding (C9).
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace IsaWitness.Cycle.Proof.S3V2.EsbRunR
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView

/-- Form-level ESB check for an inventory `canon`: every case of every form either never emits
`hint ESB`, or only encodes `EsbWord` and its execution write footprint satisfies `EsbAvoid`. -/
def EsbFormOk (canon : InventoryWitnesses) : Prop :=
  ∀ (f : Form) (wf : FormWitness f), canon f = some wf →
    ∀ {real : Type} [SailReal real] (cs : Case wf.spec.Fields),
      cs ∈ wf.spec.cases → ∀ (fields : wf.spec.Fields),
      (cs.prog real fields).CallArgs NotEsbCall (fun _ => True) ∨
        (EsbWord (wf.spec.encode fields) = true ∧
          EsbAvoid (execWritesFp (censusWritesNC wf ++ callWrites wf.effects.calls)))

private theorem callArgs_mono {Q1 Q2 : ∀ {α : Type}, State → Call α → Prop}
    (hQ : ∀ {α : Type} (u : State) (c : Call α), Q1 u c → Q2 u c)
    (p : Prog) : ∀ {G : Regs → Prop}, p.CallArgs Q1 G → p.CallArgs Q2 G := by
  induction p with
  | done => intro G _; simp only [Prog.CallArgs]
  | setRegs _ _ _ ih => intro G hp; simp only [Prog.CallArgs] at hp ⊢; exact ih hp
  | bump _ _ ih => intro G hp; simp only [Prog.CallArgs] at hp ⊢; exact ih hp
  | skip _ _ ih => intro G hp; simp only [Prog.CallArgs] at hp ⊢; exact ih hp
  | peek _ _ ih => intro G hp; simp only [Prog.CallArgs] at hp ⊢; exact fun v => ih v (hp v)
  | choose _ _ _ ih => intro G hp; simp only [Prog.CallArgs] at hp ⊢; exact fun v => ih v (hp v)
  | test _ _ _ iht ihe => intro G hp; simp only [Prog.CallArgs] at hp ⊢; exact ⟨iht hp.1, ihe hp.2⟩
  | call _ _ ih =>
    intro G hp; simp only [Prog.CallArgs] at hp ⊢
    exact ⟨fun u hu => hQ u _ (hp.1 u hu), fun v => ih v (hp.2 v)⟩
  | raise _ => intro G _; simp only [Prog.CallArgs]

private theorem callArgs_const {Q : ∀ {α : Type}, State → Call α → Prop}
    (hQ : ∀ {α : Type} (u : State) (c : Call α), Q u c)
    (p : Prog) : ∀ {G : Regs → Prop}, p.CallArgs Q G := by
  induction p with
  | done => intro G; simp only [Prog.CallArgs]
  | setRegs _ _ _ ih => intro G; simp only [Prog.CallArgs]; exact ih
  | bump _ _ ih => intro G; simp only [Prog.CallArgs]; exact ih
  | skip _ _ ih => intro G; simp only [Prog.CallArgs]; exact ih
  | peek _ _ ih => intro G; simp only [Prog.CallArgs]; exact fun v => ih v
  | choose _ _ _ ih => intro G; simp only [Prog.CallArgs]; exact fun v => ih v
  | test _ _ _ iht ihe => intro G; simp only [Prog.CallArgs]; exact ⟨iht, ihe⟩
  | call _ _ ih => intro G; simp only [Prog.CallArgs]; exact ⟨fun u _ => hQ u _, fun v => ih v⟩
  | raise _ => intro G; simp only [Prog.CallArgs]

private theorem classify_encode {inv : InventoryWitnesses} {w : BitVec 32} {d : DecodedForm inv}
    (h : classify inv w = some d) : d.witness.spec.encode d.fields = w := by
  unfold classify at h
  cases hf : classifyForm w with
  | none => simp [hf] at h
  | some f =>
    simp only [hf] at h
    split at h
    · cases h
    · rename_i W hinv
      split at h
      · rename_i hm
        simp only [Option.some.injEq] at h
        subst h
        exact Classical.choose_spec (W.spec.encode_onto w hm.1 hm.2)
      · cases h

private theorem classifyAbove_encode {inv : InventoryWitnesses} {see : Int} {w : BitVec 32}
    {d : DecodedForm inv} (h : classifyAbove inv see w = some d) :
    d.witness.spec.encode d.fields = w := by
  unfold classifyAbove at h
  cases hf : classifyFormAbove see w with
  | none => simp [hf] at h
  | some f =>
    simp only [hf] at h
    split at h
    · cases h
    · rename_i W hinv
      split at h
      · rename_i hm
        simp only [Option.some.injEq] at h
        subst h
        exact Classical.choose_spec (W.spec.encode_onto w hm.1 hm.2)
      · cases h

private theorem execForm_encode {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {w : BitVec 32} {sX sExec : State} {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (hE : ExecForm real inv w sX sExec d cs) :
    d.witness.spec.encode d.fields = w := by
  rcases hE.2.2 with ⟨hcl, _⟩ | ⟨_, _, _, _, _, _, _, _, hcla, _⟩
  · exact classify_encode hcl
  · exact classifyAbove_encode hcla

private theorem esbCallFacts_transport {r1 r2 : Regs}
    (hA : r2.PSTATE.A = r1.PSTATE.A)
    (hF : r2.FeatureImpl = r1.FeatureImpl)
    (hS : Register.SCR_EL3.get r2 = Register.SCR_EL3.get r1)
    (hH : Register.HCR_EL2.get r2 = Register.HCR_EL2.get r1)
    (hE : _get_EDSCR_Type_INTdis (Register._EDSCR.get r2) =
      _get_EDSCR_Type_INTdis (Register._EDSCR.get r1))
    (h1 : r1.PSTATE.A = 0#1) (h2 : VEsbActive r1 = false)
    (h3 : _get_EDSCR_Type_INTdis (Register._EDSCR.get r1) = 0b00#2) :
    EsbCallFacts r2 := by
  have hEl2 : SimdAccess.el2At r2 = SimdAccess.el2At r1 := by
    unfold SimdAccess.el2At SimdAccess.hasEL2 SimdAccess.hasEL3 SimdAccess.nonSecure
      SimdAccess.secureEL2 SimdAccess.secureEL2Allowed featureAt
    rw [hF, hS]
  refine ⟨hA.trans h1, ?_, hE.trans h3⟩
  rw [hEl2, hH]
  exact h2

/-- D899: discharges `S3V2Top.Facts.esbRunR_callArgs`. -/
theorem esbRunR_callArgs_proved [hRE : IsaWitness.ModelIface.Step.S3ReachEsb.Facts]
    (hS4 : s4_fetchInstr_stmt) {canon : InventoryWitnesses} (hOk : EsbFormOk canon) :
    S3V2F.esbRunR_callArgs canon := by
  intro real _ inv s c acc H sF sX sExec drawn w d cs hReach hE
  have hCan : canon d.form = some d.witness := H.invCanon d.form d.witness d.inInv
  rcases hOk d.form d.witness hCan cs hE.1 d.fields with hNot | ⟨hEsbEnc, hAvoid⟩
  · exact callArgs_mono (fun _ _ h => Or.inl h) _ hNot
  · have hEsbW : EsbWord w = true := by rw [← execForm_encode hE]; exact hEsbEnc
    obtain ⟨⟨alt, hMem, pa, attrs, nG, gp, hOkAlt, hw⟩, hA, hF, hS, hH, hEd⟩ :=
      hRE.reachExec_esb_word hS4 H.ready H.syncCfg H.hacc H.tr H.hnoIllegal H.noResidual
        H.hnoReset hReach
    have ⟨h1, h2, h3⟩ := H.esbCfg alt hMem pa attrs nG gp hOkAlt (hw ▸ hEsbW)
    have hFacts : EsbCallFacts sX.regs :=
      esbCallFacts_transport hA hF hS hH hEd h1 h2 h3
    exact callArgs_const (fun _ _ => Or.inr ⟨hFacts, hAvoid⟩) _

end IsaWitness.Cycle.Proof.S3V2.EsbRunR
