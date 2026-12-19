/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
public import IsaWitness.Cycle.Proof.S3V2.Class
public import IsaWitness.Cycle.Interface.StateFacts

@[expose] public noncomputable section

/-! # User Lane L1: `seeRaised_projection` (v10 `Cycle/Proof/SeeProjection.lean`) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.ModelIface.Model

namespace IsaWitness.Cycle.Proof.User
set_option autoImplicit false

private theorem undef_pure {α : Type} (u : Undef α) (hu : u.Safe) (l : ChoiceLabel) (s : State) :
    ∃ v, u.run l s = .ok v s := by
  cases u with
  | bits _ => exact ⟨_, rfl⟩
  | bool => exact ⟨_, rfl⟩
  | int => exact ⟨_, rfl⟩
  | nat => exact ⟨_, rfl⟩
  | range lo hi =>
    change lo ≤ hi at hu
    simp only [Undef.run, PreSail.undefined_range_at, hu, ↓reduceIte, bind, EStateM.bind, pure,
      EStateM.pure, PreSail.chooseAt]
    exact ⟨_, rfl⟩
  | real => exact ⟨_, rfl⟩
  | model _ => exact hu l s

private theorem skipState_regs' (ks : List Nat) (s : State) :
    (skipState ks s).regs = s.regs := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

private theorem run_skip' (ks : Regs → List Nat) (k : Prog) (s : State) :
    (Prog.skip ks k).run s = k.run (skipState (ks s.regs) s) := by
  have h : ∀ (ls : List Nat) (s : State),
      (do skipSites ls; k.run : SailM Unit) s = k.run (skipState ls s) := by
    intro ls; induction ls with
    | nil => intro s; rfl
    | cons a ls ih => intro s; exact ih (bumpState a s)
  exact h (ks s.regs) s

private theorem projRegs_of_frames_see {s : State} {g : Regs → Regs}
    (fr : Footprint.Frames [.bInt .SEE] g) :
    (projRegs { s with regs := g s.regs }, (g s.regs)._PC) = (projRegs s, s.regs._PC) := by
  have hRest : Footprint.restore [.bInt .SEE] s.regs (g s.regs) = s.regs := fr s.regs
  have copy_eq : ∀ {l : Loc}, LocAlg.overlap l (.bInt .SEE) = false →
      l.copy (g s.regs) s.regs = s.regs := by
    intro l hd
    have hcomm := LocAlg.copy_restore_comm (l := l) (fp := [.bInt .SEE])
      (fun l' hl' => by simp only [List.mem_singleton] at hl'; subst hl'; exact hd)
      (g s.regs) s.regs (g s.regs)
    rw [hRest, LocAlg.copy_self] at hcomm
    exact hcomm.trans hRest
  have hE : (g s.regs).PSTATE.EL = s.regs.PSTATE.EL := by
    have h := congrArg (fun r : Regs => r.PSTATE.EL) (copy_eq (l := .pstate .EL) rfl)
    simpa [Loc.copy, PField.set, PField.get] using h
  have hPC : (g s.regs)._PC = s.regs._PC := by
    have h := congrArg (fun r : Regs => r._PC) (copy_eq (l := .field ._PC) rfl)
    simpa [Loc.copy] using h
  have hSP : (g s.regs).SP_EL0 = s.regs.SP_EL0 := by
    have h := congrArg (fun r : Regs => r.SP_EL0) (copy_eq (l := .field .SP_EL0) rfl)
    simpa [Loc.copy] using h
  have hFPCR : (g s.regs).FPCR = s.regs.FPCR := by
    have h := congrArg (fun r : Regs => r.FPCR) (copy_eq (l := .field .FPCR) rfl)
    simpa [Loc.copy] using h
  have hFPSR : (g s.regs).FPSR = s.regs.FPSR := by
    have h := congrArg (fun r : Regs => r.FPSR) (copy_eq (l := .field .FPSR) rfl)
    simpa [Loc.copy] using h
  have hT0 : (g s.regs).bank_BitVec_64 .TPIDR_EL0 = s.regs.bank_BitVec_64 .TPIDR_EL0 := by
    have h := congrArg (fun r : Regs => r.bank_BitVec_64 .TPIDR_EL0)
      (copy_eq (l := .bBitVec_64 .TPIDR_EL0) rfl)
    simpa [Loc.copy] using h
  have hTR : (g s.regs).bank_BitVec_64 .TPIDRRO_EL0 = s.regs.bank_BitVec_64 .TPIDRRO_EL0 := by
    have h := congrArg (fun r : Regs => r.bank_BitVec_64 .TPIDRRO_EL0)
      (copy_eq (l := .bBitVec_64 .TPIDRRO_EL0) rfl)
    simpa [Loc.copy] using h
  have hNZ := copy_eq (l := .nzcv) rfl
  have hN : (g s.regs).PSTATE.N = s.regs.PSTATE.N := by
    have h := congrArg (fun r : Regs => r.PSTATE.N) hNZ; simpa [Loc.copy] using h
  have hZ : (g s.regs).PSTATE.Z = s.regs.PSTATE.Z := by
    have h := congrArg (fun r : Regs => r.PSTATE.Z) hNZ; simpa [Loc.copy] using h
  have hC : (g s.regs).PSTATE.C = s.regs.PSTATE.C := by
    have h := congrArg (fun r : Regs => r.PSTATE.C) hNZ; simpa [Loc.copy] using h
  have hV : (g s.regs).PSTATE.V = s.regs.PSTATE.V := by
    have h := congrArg (fun r : Regs => r.PSTATE.V) hNZ; simpa [Loc.copy] using h
  have hGpr : (fun i : Fin 31 => (g s.regs).gpr[i]) = (fun i : Fin 31 => s.regs.gpr[i]) := by
    funext i
    have h := congrArg (fun r : Regs => r.gpr[i]) (copy_eq (l := .gpr i) rfl)
    simpa [Loc.copy] using h
  have hZreg : (fun i : Fin 32 => BitVec.extractLsb' 0 128 (g s.regs)._Z[i]) =
      (fun i : Fin 32 => BitVec.extractLsb' 0 128 s.regs._Z[i]) := by
    funext i
    have h := congrArg (fun r : Regs => r._Z[i]) (copy_eq (l := .z i) rfl)
    have hz : (g s.regs)._Z[i] = s.regs._Z[i] := by simpa [Loc.copy] using h
    rw [hz]
  refine Prod.ext ?_ hPC
  by_cases hEL : s.regs.PSTATE.EL = 0#2
  · unfold projRegs
    simp only [hE, hEL, beq_self_eq_true, ↓reduceIte, hPC, hSP, hGpr, hZreg,
      hFPCR, hFPSR, hT0, hTR, hN, hZ, hC, hV]
  · have hS0 : (s.regs.PSTATE.EL == 0#2) = false := beq_false_of_ne hEL
    have hELR1 : (g s.regs).bank_BitVec_64 .ELR_EL1 = s.regs.bank_BitVec_64 .ELR_EL1 := by
      have h := congrArg (fun r : Regs => r.bank_BitVec_64 .ELR_EL1)
        (copy_eq (l := .bBitVec_64 .ELR_EL1) rfl)
      simpa [Loc.copy] using h
    have hELR2 : (g s.regs).bank_BitVec_64 .ELR_EL2 = s.regs.bank_BitVec_64 .ELR_EL2 := by
      have h := congrArg (fun r : Regs => r.bank_BitVec_64 .ELR_EL2)
        (copy_eq (l := .bBitVec_64 .ELR_EL2) rfl)
      simpa [Loc.copy] using h
    have hELR3 : (g s.regs).bank_BitVec_64 .ELR_EL3 = s.regs.bank_BitVec_64 .ELR_EL3 := by
      have h := congrArg (fun r : Regs => r.bank_BitVec_64 .ELR_EL3)
        (copy_eq (l := .bBitVec_64 .ELR_EL3) rfl)
      simpa [Loc.copy] using h
    have hSPSR1 : (g s.regs).bank_BitVec_64 .SPSR_EL1 = s.regs.bank_BitVec_64 .SPSR_EL1 := by
      have h := congrArg (fun r : Regs => r.bank_BitVec_64 .SPSR_EL1)
        (copy_eq (l := .bBitVec_64 .SPSR_EL1) rfl)
      simpa [Loc.copy] using h
    have hSPSR2 : (g s.regs).bank_BitVec_64 .SPSR_EL2 = s.regs.bank_BitVec_64 .SPSR_EL2 := by
      have h := congrArg (fun r : Regs => r.bank_BitVec_64 .SPSR_EL2)
        (copy_eq (l := .bBitVec_64 .SPSR_EL2) rfl)
      simpa [Loc.copy] using h
    have hSPSR3 : (g s.regs).bank_BitVec_64 .SPSR_EL3 = s.regs.bank_BitVec_64 .SPSR_EL3 := by
      have h := congrArg (fun r : Regs => r.bank_BitVec_64 .SPSR_EL3)
        (copy_eq (l := .bBitVec_64 .SPSR_EL3) rfl)
      simpa [Loc.copy] using h
    unfold projRegs elrAt spsrAt
    simp only [hE, hS0, Bool.false_eq_true, ↓reduceIte, hELR1, hELR2, hELR3,
      hSPSR1, hSPSR2, hSPSR3, hSP, hGpr, hZreg, hFPCR, hFPSR, hT0, hTR]

private theorem clean_projection (hP : PrimNoSee) {p : Prog}
    (hp : IsaWitness.Cycle.Proof.S3V2.SeeRetryInv.Prog.SeeClean p) :
    p.DrawsSafe → ∀ {s t : State} {e : exception}, p.run s = .error (.User e) t →
      IsSEE e = true → (projRegs t, t.regs._PC) = (projRegs s, s.regs._PC) := by
  induction hp with
  | done => intro _ s t e h; cases h
  | setRegsSee hfr _ ih =>
    intro hD s t e h hs
    exact (ih hD h hs).trans (projRegs_of_frames_see (s := s) (hfr s))
  | setRegs hk =>
    intro hD s t e h hs
    exact absurd hs (by rw [hk.run hP hD h]; decide)
  | @bump site k _ ih =>
    intro hD s t e h hs
    exact ih hD (s := bumpState site s) h hs
  | @skip ks k _ ih =>
    intro hD s t e h hs
    rw [run_skip'] at h
    have hr : (skipState (ks s.regs) s).regs = s.regs := skipState_regs' (ks s.regs) s
    have q : (projRegs (skipState (ks s.regs) s), (skipState (ks s.regs) s).regs._PC) =
        (projRegs s, s.regs._PC) := by
      unfold projRegs elrAt spsrAt; simp only [hr]
    exact (ih hD h hs).trans q
  | peek _ ih => intro hD s t e h hs; exact ih _ (hD _) h hs
  | @choose α site u k _ ih =>
    intro hD s t e h hs
    simp only [Prog.DrawsSafe] at hD
    obtain ⟨v0, hv0⟩ := undef_pure u hD.1 (nextLabel site s) (bumpState site s)
    change EStateM.bind (u.run (nextLabel site s)) (fun v => (k v).run) (bumpState site s) = _
      at h
    unfold EStateM.bind at h
    rw [hv0] at h
    exact ih v0 (hD.2 v0) (s := bumpState site s) h hs
  | @test c t_p e_p _ _ iht ihe =>
    intro hD s t e h hs; simp only [Prog.DrawsSafe] at hD
    simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at h
    split at h
    · exact iht hD.1 h hs
    · exact ihe hD.2 h hs
  | @call α c k hq hk =>
    intro hD s t e h hs
    change EStateM.bind (c s).run (fun v => (k v).run) s = _ at h
    unfold EStateM.bind at h
    cases hc : (c s).run s with
    | ok v s1 =>
      rw [hc] at h
      exact absurd hs (by rw [(hk v).run hP (hD v) h]; decide)
    | error e1 t1 =>
      rw [hc] at h; cases h
      exact absurd hs (by rw [hP.call (c s) (hq s) _ _ _ hc]; decide)
  | raise => intro _ s t e h _; cases h; rfl

/-- A SEE raise happens before any primitive call, with only SEE writes. -/
theorem seeRaised_projection {real : Type} [SailReal real] [SailReal.Laws real]
    {canon inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (hP : PrimNoSee) (hClean : CanonSeeClean canon)
    (hDraws : ∀ (f : Form) (W : FormWitness f), canon f = some W →
      ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
    (H : S3HypG canon inv s c acc) {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (hc : cs ∈ d.witness.spec.cases) {x r : State} {e : exception}
    (hrun : (cs.prog real d.fields).run x = .error (.User e) r) (see : IsSEE e = true) :
    projRegs r = projRegs x ∧ r.regs._PC = x.regs._PC := by
  have hcan := H.invCanon _ _ d.inInv
  exact Prod.mk.inj (clean_projection hP (hClean.clean _ _ hcan real cs hc d.fields)
    (hDraws _ _ hcan cs hc d.fields) hrun see)

end IsaWitness.Cycle.Proof.User
