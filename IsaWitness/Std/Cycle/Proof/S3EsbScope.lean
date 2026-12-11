/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3EsbInventory
public import IsaWitness.Std.Cycle.Proof.S3EsbLink
public import IsaWitness.Std.Cycle.Proof.S3CensusFp
public import IsaWitness.Std.Cycle.Proof.S3TakenFp
public import IsaWitness.Std.Forms.System.FeatureHints
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Cycle.Proof.S3EsbInventoryBase
import all IsaWitness.Std.Cycle.Proof.S3TakenFp
import all IsaWitness.Std.Cycle.OutcomeFootprint
import all IsaWitness.Std.Forms.System.FeatureHints
import all IsaWitness.Std.Forms.System.FeatureHints.Defs
import all IsaWitness.Std.Cycle.Proof.S3CensusFp

/-!
# S3: the `ESB` run condition (decision 150, cleanup 3.5)

`esbRunR_callArgs`: every call of a run's program either is not the hint-`ESB` call, or the run executes the
`ESB` form. In the second case the three facts hold at the decode state, and the form's footprint avoids the five
registers they read. `esbFacts_of_runR` gives the facts at the call state.
-/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- The footprint avoids the five registers `EsbCallFacts` reads. -/
@[expose] def EsbAvoid (W : Footprint) : Prop :=
  (∀ l ∈ W, UserView.LocAlg.overlap (.pstate .A) l = false) ∧
  (∀ l ∈ W, UserView.LocAlg.overlap (.field .FeatureImpl) l = false) ∧
  (∀ l ∈ W, UserView.LocAlg.overlap (.bBitVec_64 .SCR_EL3) l = false) ∧
  (∀ l ∈ W, UserView.LocAlg.overlap (.bBitVec_64 .HCR_EL2) l = false) ∧
  (∀ l ∈ W, UserView.LocAlg.overlap (.bBitVec_32 ._EDSCR) l = false)

/-- The run condition: not the hint-`ESB` call, or the facts at the decode state with an avoiding footprint. -/
@[expose] def EsbRunR (W : Footprint) (sX : State) {α : Type} (u : State) (c : Call α) : Prop :=
  NotEsbCall u c ∨ (EsbCallFacts sX.regs ∧ EsbAvoid W)

/-- A call condition that holds at every call holds along every program. -/
theorem callArgs_of_forall {Q : ∀ {α : Type}, State → Call α → Prop} (hQ : ∀ {α : Type} (u : State) (c : Call α), Q u c)
    (p : Prog) : ∀ {G : Regs → Prop}, p.CallArgs Q G := by
  induction p with
  | done => intro G; simp only [Prog.CallArgs]
  | setRegs _ _ _ k ih => intro G; simp only [Prog.CallArgs]; exact ih
  | bump _ k ih => intro G; simp only [Prog.CallArgs]; exact ih
  | skip _ k ih => intro G; simp only [Prog.CallArgs]; exact ih
  | peek f k ih => intro G; simp only [Prog.CallArgs]; exact fun v => ih v
  | choose _ _ k ih => intro G; simp only [Prog.CallArgs]; exact fun v => ih v
  | test c t e iht ihe => intro G; simp only [Prog.CallArgs]; exact ⟨iht, ihe⟩
  | call c k ih => intro G; simp only [Prog.CallArgs]; exact ⟨fun s _ => hQ s _, fun v => ih v⟩
  | raise _ => intro G; simp only [Prog.CallArgs]

/-- `CallArgs` is monotone in the call condition. -/
theorem callArgs_monoQ' {Q P : ∀ {α : Type}, State → Call α → Prop}
    (h : ∀ {α : Type} (u : State) (c : Call α), Q u c → P u c) (p : Prog) :
    ∀ {G : Regs → Prop}, p.CallArgs Q G → p.CallArgs P G := by
  induction p with
  | done => intro G _; simp only [Prog.CallArgs]
  | setRegs _ _ _ k ih => intro G hp; simp only [Prog.CallArgs] at hp ⊢; exact ih hp
  | bump _ k ih => intro G hp; simp only [Prog.CallArgs] at hp ⊢; exact ih hp
  | skip _ k ih => intro G hp; simp only [Prog.CallArgs] at hp ⊢; exact ih hp
  | peek f k ih => intro G hp; simp only [Prog.CallArgs] at hp ⊢; exact fun v => ih v (hp v)
  | choose _ _ k ih => intro G hp; simp only [Prog.CallArgs] at hp ⊢; exact fun v => ih v (hp v)
  | test c t e iht ihe => intro G hp; simp only [Prog.CallArgs] at hp ⊢; exact ⟨iht hp.1, ihe hp.2⟩
  | call c k ih => intro G hp; simp only [Prog.CallArgs] at hp ⊢; exact ⟨fun s hs => h s _ (hp.1 s hs), fun v => ih v (hp.2 v)⟩
  | raise _ => intro G _; simp only [Prog.CallArgs]

/-- The `ESB` form's census footprint avoids the five registers. -/
theorem esbAvoid_esb :
    EsbAvoid (execWritesFp (censusWritesNC Forms.System.Esb.witness ++ callWrites Forms.System.Esb.witness.effects.calls)) := by
  unfold EsbAvoid
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem esbAvoid_of_inv {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3Hyp inv s c acc) {f : Form} {wit : FormWitness f} (hInv : inv f = some wit)
    (hf : f = .«esb_aarch64_instrs_system_hints») :
    EsbAvoid (execWritesFp (censusWritesNC wit ++ callWrites wit.effects.calls)) := by
  subst hf
  have h := H.invCanon _ _ hInv
  have hT : fullInventory .«esb_aarch64_instrs_system_hints» = some Forms.System.Esb.witness := rfl
  rw [hT] at h
  obtain rfl := Option.some.inj h
  exact esbAvoid_esb

/-- **The run condition along a run's program.** -/
theorem esbRunR_callArgs {real : Type} [SailReal real] {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : S3Hyp inv s c acc) {sF sX sExec : State} {drawn : __InstrEnc × BitVec 32}
    {w : BitVec 32} {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (hReach : ReachExec s sF sX drawn w) (hE : ExecForm real inv w sX sExec d cs) :
    (cs.prog real d.fields).CallArgs
      (EsbRunR (execWritesFp (censusWritesNC d.witness ++ callWrites d.witness.effects.calls)) sX) (fun _ => True) := by
  by_cases hf : d.form = .«esb_aarch64_instrs_system_hints»
  · have hF := reachExec_esbCallFacts H.toS3HypBase hReach (execForm_esbWord hE hf)
    have hA := esbAvoid_of_inv H d.inInv hf
    exact callArgs_of_forall (fun _ _ => Or.inr ⟨hF, hA⟩) _
  · exact callArgs_monoQ' (fun _ _ h => Or.inl h) _
      (noEsb_inventory d.form d.witness (H.invCanon _ _ d.inInv) hf cs hE.1 real d.fields)

/-- At a hint-`ESB` call, the run condition gives the three facts at the call state. -/
theorem esbFacts_of_runR {W : Footprint} {sX u : State} {op : UserSysOp} (hI : ExecInvW W sX u)
    (h : EsbRunR W sX u (Call.userSys op)) : op = .hint .SystemHintOp_ESB → EsbCallFacts u.regs := by
  rintro rfl
  rcases h with h | ⟨hF, hA, hFI, hS, hH, hE⟩
  · exact (h : False).elim
  · exact esbCallFacts_execInvW_of hA hFI hS hH hE hI hF

end

end IsaWitness.Std.Cycle.Proof
