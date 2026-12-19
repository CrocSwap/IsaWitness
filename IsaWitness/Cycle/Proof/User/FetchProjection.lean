/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Cycle.Proof.S3V2.PartMid
public import IsaWitness.ModelIface.Arch.Interface.S3Fetch

@[expose] public noncomputable section

/-! # User Lane L1: `projRegs_of_reachExec`, `svcHost_of_reachExec`, `fetchWord_of_reachExec` -/

open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Cycle.Proof.S3V2
open IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Release
open IsaWitness.ModelIface.Step.S3ExecChain (userMidFp)

namespace IsaWitness.Cycle.Proof.User
set_option autoImplicit false


private theorem copy_eq_of_restore_disj' {l : Loc} {W : Footprint}
    (hd : ∀ l' ∈ W, LocAlg.overlap l l' = false) {a b : Regs}
    (h : W.restore a b = a) : l.copy b a = a := by
  have hcomm := LocAlg.copy_restore_comm hd b a b
  rw [h, LocAlg.copy_self] at hcomm
  exact hcomm.trans h

private theorem userMidFp_disj_hcr :
    ∀ l ∈ userMidFp, LocAlg.overlap (.bBitVec_64 .HCR_EL2) l = false := by decide

private theorem userMidFp_disj_gpr (i : Fin 31) :
    ∀ l ∈ userMidFp, LocAlg.overlap (.gpr i) l = false := by
  intro l hl; simp only [userMidFp, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem userMidFp_disj_z (i : Fin 32) :
    ∀ l ∈ userMidFp, LocAlg.overlap (.z i) l = false := by
  intro l hl; simp only [userMidFp, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem projRegs_of_restore_userMidFp {sF sX : State}
    (hEL : sF.regs.PSTATE.EL = 0#2)
    (hRest : Footprint.restore userMidFp sF.regs sX.regs = sF.regs) :
    projRegs sX = projRegs sF := by
  have hE : sX.regs.PSTATE.EL = sF.regs.PSTATE.EL := by
    have h := congrArg (fun r : Regs => r.PSTATE.EL)
      (copy_eq_of_restore_disj' (l := .pstate .EL) (by decide) hRest)
    simpa [Loc.copy, PField.set, PField.get] using h
  have hPC : sX.regs._PC = sF.regs._PC := by
    have h := congrArg (fun r : Regs => r._PC)
      (copy_eq_of_restore_disj' (l := .field ._PC) (by decide) hRest)
    simpa [Loc.copy] using h
  have hSP : sX.regs.SP_EL0 = sF.regs.SP_EL0 := by
    have h := congrArg (fun r : Regs => r.SP_EL0)
      (copy_eq_of_restore_disj' (l := .field .SP_EL0) (by decide) hRest)
    simpa [Loc.copy] using h
  have hFPCR : sX.regs.FPCR = sF.regs.FPCR := by
    have h := congrArg (fun r : Regs => r.FPCR)
      (copy_eq_of_restore_disj' (l := .field .FPCR) (by decide) hRest)
    simpa [Loc.copy] using h
  have hFPSR : sX.regs.FPSR = sF.regs.FPSR := by
    have h := congrArg (fun r : Regs => r.FPSR)
      (copy_eq_of_restore_disj' (l := .field .FPSR) (by decide) hRest)
    simpa [Loc.copy] using h
  have hT0 : sX.regs.bank_BitVec_64 .TPIDR_EL0 = sF.regs.bank_BitVec_64 .TPIDR_EL0 := by
    have h := congrArg (fun r : Regs => r.bank_BitVec_64 .TPIDR_EL0)
      (copy_eq_of_restore_disj' (l := .bBitVec_64 .TPIDR_EL0) (by decide) hRest)
    simpa [Loc.copy] using h
  have hTR : sX.regs.bank_BitVec_64 .TPIDRRO_EL0 = sF.regs.bank_BitVec_64 .TPIDRRO_EL0 := by
    have h := congrArg (fun r : Regs => r.bank_BitVec_64 .TPIDRRO_EL0)
      (copy_eq_of_restore_disj' (l := .bBitVec_64 .TPIDRRO_EL0) (by decide) hRest)
    simpa [Loc.copy] using h
  have hNZ := copy_eq_of_restore_disj' (l := .nzcv) (by decide) hRest
  have hN : sX.regs.PSTATE.N = sF.regs.PSTATE.N := by
    have h := congrArg (fun r : Regs => r.PSTATE.N) hNZ; simpa [Loc.copy] using h
  have hZ : sX.regs.PSTATE.Z = sF.regs.PSTATE.Z := by
    have h := congrArg (fun r : Regs => r.PSTATE.Z) hNZ; simpa [Loc.copy] using h
  have hC : sX.regs.PSTATE.C = sF.regs.PSTATE.C := by
    have h := congrArg (fun r : Regs => r.PSTATE.C) hNZ; simpa [Loc.copy] using h
  have hV : sX.regs.PSTATE.V = sF.regs.PSTATE.V := by
    have h := congrArg (fun r : Regs => r.PSTATE.V) hNZ; simpa [Loc.copy] using h
  have hGpr : (fun i : Fin 31 => sX.regs.gpr[i]) = (fun i : Fin 31 => sF.regs.gpr[i]) := by
    funext i
    have h := congrArg (fun r : Regs => r.gpr[i])
      (copy_eq_of_restore_disj' (l := .gpr i) (userMidFp_disj_gpr i) hRest)
    simpa [Loc.copy] using h
  have hVlow : (fun i : Fin 32 => BitVec.extractLsb' 0 128 sX.regs._Z[i]) =
      (fun i : Fin 32 => BitVec.extractLsb' 0 128 sF.regs._Z[i]) := by
    funext i
    have h := congrArg (fun r : Regs => r._Z[i])
      (copy_eq_of_restore_disj' (l := .z i) (userMidFp_disj_z i) hRest)
    have h' : sX.regs._Z[i] = sF.regs._Z[i] := by simpa [Loc.copy] using h
    rw [h']
  unfold projRegs
  simp only [hE, hEL, beq_self_eq_true, ↓reduceIte, hPC, hSP, hGpr, hVlow,
    hFPCR, hFPSR, hT0, hTR, hN, hZ, hC, hV]

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [hEC : IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [hF : IsaWitness.ModelIface.Arch.S3Fetch.Facts]

theorem fetchWord_of_reachExec
    {canon inv : InventoryWitnesses} {s sF sX : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hCL : ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG canon inv s c acc) (reach : ReachExec s sF sX drawn w) :
    ∃ alt ∈ (Translate.translate c (memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧
        w = readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa := by
  obtain ⟨s4, hRF, hF, _⟩ := reach
  have hSA := IsaWitness.ModelIface.Arch.S3Fetch.Facts.singleAlt
  obtain ⟨_, _, _, _, _, _, _, alt, hm, pa, a, nG, gp, hok, _, hw⟩ :=
    fetchInstr_ok_facts_v2 hCL hSA hS4 H hRF hF
  exact ⟨alt, hm, pa, a, nG, gp, hok, hw⟩

theorem projRegs_of_reachExec
    {canon inv : InventoryWitnesses} {s sF sX : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hCL : ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG canon inv s c acc) (reach : ReachExec s sF sX drawn w) :
    projRegs sX = projRegs s := by
  obtain ⟨s4, hRF, hFetch, hMid⟩ := reach
  obtain ⟨hFRegs, hCF, _, h4Regs, _, _, _, _⟩ :=
    fetchInstr_ok_facts_v2 hCL hF.singleAlt hS4 H hRF hFetch
  obtain ⟨sX', hMid', _, _, _, _, _, hRest⟩ := hEC.userMid_step sF .__A64 w hCF
  have hsx : sX = sX' := by
    have := hMid.symm.trans hMid'
    cases this; rfl
  subst hsx
  have h1 : projRegs sX = projRegs sF := projRegs_of_restore_userMidFp hCF.1.user.el0 hRest
  have h2 : projRegs sF = projRegs s4 := by
    unfold projRegs; rw [hFRegs]; rfl
  have h3 : projRegs s4 = projRegs s := by
    unfold projRegs; rw [h4Regs]; rfl
  exact h1.trans (h2.trans h3)

theorem svcHost_of_reachExec
    {canon inv : InventoryWitnesses} {s sF sX : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hCL : ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (host : SvcHost s) (H : S3HypFullG canon inv s c acc)
    (reach : ReachExec s sF sX drawn w) : SvcHost sX := by
  obtain ⟨s4, hRF, hFetch, hMid⟩ := reach
  obtain ⟨hFRegs, hCF, _, h4Regs, _, _, _, _⟩ :=
    fetchInstr_ok_facts_v2 hCL hF.singleAlt hS4 H hRF hFetch
  obtain ⟨sX', hMid', _, _, _, _, _, hRest⟩ := hEC.userMid_step sF .__A64 w hCF
  have hsx : sX = sX' := by
    have := hMid.symm.trans hMid'
    cases this; rfl
  subst hsx
  have hcopy := copy_eq_of_restore_disj' userMidFp_disj_hcr hRest
  have hEq : Register.HCR_EL2.get sX.regs = Register.HCR_EL2.get sF.regs := by
    have := congrArg (fun r : Regs => r.bank_BitVec_64 .HCR_EL2) hcopy
    simpa [Loc.copy, Register.HCR_EL2, Regs.ref_BitVec_64] using this
  have hF4 : Register.HCR_EL2.get sF.regs = Register.HCR_EL2.get s4.regs := by
    rw [hFRegs]; rfl
  have h4s : Register.HCR_EL2.get s4.regs = Register.HCR_EL2.get s.regs := by
    rw [h4Regs]; rfl
  unfold SvcHost
  rw [hEq, hF4, h4s]
  exact host

end IsaWitness.Cycle.Proof.User
