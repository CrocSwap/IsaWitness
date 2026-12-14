/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.S3V2.SysCalls
public import IsaWitness.Cycle.Proof.S3V2.DcVaLeaves
public import IsaWitness.ModelIface.Step.Interface.S3SysCallsSub
public import IsaWitness.ModelIface.Step.Interface.S3ReachEsb
public import IsaWitness.ModelIface.Arch.Interface.S3El3Traps

@[expose] public noncomputable section
/-!
# S3 V2 `SysCallsSubDispatchers` (D1029)

Constructs `SysCalls.SysCallsSubDispatchers canon` from `Step.S3SysCallsSub.Facts`,
`Step.S3ReachEsb.Facts`, `Arch.S3El3Traps.Facts`, and `s4_fetchInstr_stmt`.
-/
set_option autoImplicit false

namespace IsaWitness.Cycle.Proof.S3V2.SysCallsSub
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb
open IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.ModelIface.Step.S3SysCallsSub
open IsaWitness.Cycle.Proof.S3V2.SysCalls
open IsaWitness.Cycle.Proof.S3V2.DcVaLeaves

private theorem stepOK_to_runOK2 {α : Type} {Is Iw E : State → Prop}
    {r : EStateM.Result (Sail.Error exception) State α}
    (h : StepOK Is Iw E r) : RunOK2 Is Iw E r := by
  cases r with
  | ok a t => exact h
  | error e t => cases e <;> exact h

private theorem runOK2_to_stepOK {α : Type} {Is Iw E : State → Prop}
    {r : EStateM.Result (Sail.Error exception) State α}
    (h : RunOK2 Is Iw E r) : StepOK Is Iw E r := by
  cases r with
  | ok a t => exact h
  | error e t => cases e <;> exact h

private theorem el2At_eq {W : Footprint} {sX v : State} (hv : ExecInvW W sX v) :
    SimdAccess.el2At v.regs = SimdAccess.el2At sX.regs := by
  have hA := hv.1.2
  have hF : sX.regs.FeatureImpl = v.regs.FeatureImpl := by
    have := congrArg (fun q : Regs => q.FeatureImpl)
      (hA (.field .FeatureImpl) (by unfold Iesb.entryReadLocs; decide))
    simpa [Loc.copy] using this
  have hS : sX.regs.bank_BitVec_64 .SCR_EL3 = v.regs.bank_BitVec_64 .SCR_EL3 := by
    have := congrArg (fun q : Regs => q.bank_BitVec_64 .SCR_EL3)
      (hA (.bBitVec_64 .SCR_EL3) (by unfold Iesb.entryReadLocs; decide))
    simpa [Loc.copy] using this
  unfold SimdAccess.el2At SimdAccess.hasEL2 SimdAccess.hasEL3 SimdAccess.nonSecure
    SimdAccess.secureEL2 SimdAccess.secureEL2Allowed featureAt
  simp only [hF, Register.SCR_EL3, Regs.ref_BitVec_64, hS]

private theorem trap024_of_facts
    [hEl3 : IsaWitness.ModelIface.Arch.S3El3Traps.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [hSC : IsaWitness.ModelIface.Step.S3SysCallsSub.Facts]
    {W : Footprint} {sX : State} (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) :
    Trap024OK W sX (CallTaken W sX) := by
  have hEd : EdscrPreserved12 := fun el' rec ret off s t' hel' hc hq hNoBrbe hrun =>
    hEl3.takeException_preserves_edscr el' rec ret off s t'
      (hel'.elim Or.inl (fun h2 => Or.inr (Or.inl h2))) hc hq hNoBrbe hrun
  intro v target ec hv hec hT
  obtain ⟨final, mid, rec, hrun, hNoFarB, hEL, hmr, hmm, hmt, hRec, hEdF⟩ :=
    hSC.sysTrap024_receipt hEd hv target ec hec hT
  have hel : target = 1#2 ∨ target = 2#2 := hT.elim Or.inl (fun h2 => Or.inr h2.1)
  have hEl2 : target = EL2 → SimdAccess.el2At v.regs = true := by
    intro h2
    rcases hT with h1 | ⟨_, he2⟩
    · exact absurd (h1.symm.trans h2) (by decide)
    · exact (el2At_eq hv).trans he2
  have hNoFar : reportsFar rec.exceptype = true →
      final.regs.bank_BitVec_64 (Cycle.farOf target) = rec.vaddress := by
    rw [hNoFarB]; intro h; cases h
  exact ⟨final, hrun, Or.inl (excTakenDone_of_receipt12 hFp ha64 hv rfl rfl hv.1.1.2.2.2.2.2
    hmr hmm hmt hel hEL hEl2 hNoFar hRec hEdF)⟩

private theorem leaf_to_ps {W : Footprint} {sX : State} {leaf : SysLeaf}
    (hLeaf : SysLeafOK W sX leaf) {op0 op1 crn crm op2 t : Int} (ht : 0 ≤ t ∧ t ≤ 31) :
    ∀ el, Ps W sX (ExecW sX) (CallTaken W sX) (leaf el
      (integer_subrange op0 1 0) (integer_subrange op1 2 0)
      (integer_subrange crn 3 0) (integer_subrange op2 2 0)
      (integer_subrange crm 3 0) t) :=
  fun el s hs => runOK2_to_stepOK (hLeaf el _ _ _ _ _ t ht s hs)

theorem sysCallsSubDispatchers (canon : InventoryWitnesses)
    (hS4 : s4_fetchInstr_stmt)
    [hRE : IsaWitness.ModelIface.Step.S3ReachEsb.Facts]
    [hEl3 : IsaWitness.ModelIface.Arch.S3El3Traps.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [hSC : IsaWitness.ModelIface.Step.S3SysCallsSub.Facts] :
    SysCallsSubDispatchers canon where
  gcsEn_zero := fun hGap => by
    obtain ⟨inv, s, c, acc0, sF, drawn, w, H, hReach⟩ := hGap.reach
    obtain ⟨_, _, _, hS, _, _⟩ :=
      hRE.reachExec_esb_word hS4 H.ready H.syncCfg H.hacc H.tr H.hnoIllegal H.noResidual
        H.hnoReset hReach
    rw [hS]
    exact H.gcsEnRes0 H.syncCfg.1.2.2.2.2.2.2.2.1
  read128_closed := fun hFp ha64 op0 op1 crn crm op2 t t2 himp hu =>
    stepOK_to_runOK2 (hSC.read128_step (fun _ hv => hv.1.1)
      (trap024_of_facts hFp ha64) op0 op1 crn crm op2 t t2 himp _ hu)
  write128_closed := fun hFp ha64 op0 op1 crn crm op2 t t2 himp hu =>
    stepOK_to_runOK2 (hSC.write128_step (fun _ hv => hv.1.1)
      (trap024_of_facts hFp ha64) op0 op1 crn crm op2 t t2 himp _ hu)
  instr128_closed := fun hFp ha64 op0 op1 crn crm op2 t t2 himp hu =>
    stepOK_to_runOK2 (hSC.instr128_step (fun _ hv => hv.1.1)
      (trap024_of_facts hFp ha64) op0 op1 crn crm op2 t t2 himp _ hu)
  instr_call := fun hFp ha64 hg op0 op1 crn crm op2 t ht _ himp hDcByVa hZva hNoGva hNoGzva hu =>
    stepOK_to_runOK2 (hSC.instr_step (fun _ hv => hv.1.1)
      (trap024_of_facts hFp ha64) (fun _ hv => Or.inr ⟨hv, hv.1.1.1.1.user.el0⟩)
      hg op0 op1 crn crm op2 t ht himp
      (leaf_to_ps (hDcByVa _ (by simp [dcByVaLeaves])) ht)
      (leaf_to_ps (hDcByVa _ (by simp [dcByVaLeaves])) ht)
      (leaf_to_ps (hDcByVa _ (by simp [dcByVaLeaves])) ht)
      (leaf_to_ps (hDcByVa _ (by simp [dcByVaLeaves])) ht)
      (leaf_to_ps hZva ht)
      (leaf_to_ps (hDcByVa _ (by simp [dcByVaLeaves])) ht)
      (leaf_to_ps (hDcByVa _ (by simp [dcByVaLeaves])) ht)
      (leaf_to_ps (hDcByVa _ (by simp [dcByVaLeaves])) ht)
      (leaf_to_ps (hDcByVa _ (by simp [dcByVaLeaves])) ht)
      (leaf_to_ps (hDcByVa _ (by simp [dcByVaLeaves])) ht)
      (leaf_to_ps (hDcByVa _ (by simp [dcByVaLeaves])) ht)
      hNoGva
      (leaf_to_ps (hDcByVa _ (by simp [dcByVaLeaves])) ht)
      (leaf_to_ps (hDcByVa _ (by simp [dcByVaLeaves])) ht)
      (leaf_to_ps (hDcByVa _ (by simp [dcByVaLeaves])) ht)
      (leaf_to_ps (hDcByVa _ (by simp [dcByVaLeaves])) ht)
      hNoGzva _ hu)
  instrR_call := fun hFp ha64 hg op0 op1 crn crm op2 t himp hu =>
    stepOK_to_runOK2 (hSC.instrR_step (fun _ hv => hv.1.1)
      (trap024_of_facts hFp ha64) (fun _ hv => Or.inr ⟨hv, hv.1.1.1.1.user.el0⟩)
      hg op0 op1 crn crm op2 t himp _ hu)

end IsaWitness.Cycle.Proof.S3V2.SysCallsSub
