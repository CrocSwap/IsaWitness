/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.KitStpPost
public import IsaWitness.Release.Export.CardMemArm

/-!
`stp Xt, Xt2, [Xn|SP, #imm]!` for an address that is a multiple of 8. The theorems of the same instruction in `CardMemArm`, `KitStpGpr` and
`KitStpMem` ask in addition that the 16 bytes lie in one block of 16 bytes. An ordinary pointer need not fulfil that.
-/

open IsaWitness.Release.Export.KitLdpPost (baseVal)
open IsaWitness.Release.Export.SvebM1b (reachFetchHyp)
@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate IsaWitness.Forms IsaWitness.Forms.Impl
open IsaWitness.Release.Export.KitStp IsaWitness.Release.Export.KitLdpPost IsaWitness.Release.Export.KitMem
open IsaWitness.Release.Export.KitStore IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.KitL1

namespace IsaWitness.Release.Export.KitStpPreHalf
set_option autoImplicit false

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

section Runs
variable
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  {real : Type} [SailReal real] {inv : InventoryWitnesses} {u : State}
  {canon : InventoryWitnesses} {c0 : Translate.Cfg} {acc : AccessDescriptor}

/-- `stp Xt, Xt2, [Xn|SP, #imm]!` runs, if the address is a multiple of 8. -/
theorem stpPreHalfArm
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
    (hcanon : ∀ f W, inv f = some W → (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG canon inv u c0 acc) (w : BitVec 32)
    (hcf : classifyForm w = some Forms.LoadStore.StpPre.form)
    (x : Forms.LoadStore.StpPre.Fields) (hx : Forms.LoadStore.StpPre.encode x = w)
    (hsf : x.sf = 1#1) (hov : Forms.LoadStore.StpPre.ovST x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hready : ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs) }
          = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set
          Forms.LoadStore.StpPre.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      ∀ (st : State) (D : AccessDescriptor), st.regs = Register.SEE.set
          Forms.LoadStore.StpPre.form.seeIndex s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.WriteReady st (baseVal x.Rn st.regs + Forms.LoadStore.StpPre.offset x)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false
            (Forms.LoadStore.StpPre.tc x) D st.regs)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true false ∧
        isAligned (baseVal x.Rn st.regs + Forms.LoadStore.StpPre.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 / 2) = true) :
    IsaWitness.Release.Export.CardCycle.FormRunOkAt real inv u w := by
  intro sF sX sExec drawn d cs hre hform
  have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
    case_transfer I hI (real := real) hcanon _ Forms.LoadStore.StpPre.data rfl w hcf x hx
      (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix
        Forms.LoadStore.StpPre.form.seeIndex []
        (IsaWitness.Forms.Impl.EodCases.eodW b (IsaWitness.Release.Export.KitStp.stpPreProg x)))
      (IsaWitness.Release.Export.KitStp.stpPre_shape x hsf hov real) d' hd' c' hc'
  obtain ⟨hb0, hsp0, hl0, hr0⟩ := hready sX ⟨sF, drawn, hre⟩
  have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
      ∃ t, (c'.prog real d'.fields).run sX = .ok () t ∧ t.regs.PSTATE.EL = 0#2 := by
    intro d' hd' c' hc'
    obtain ⟨st, t1, t, est, -, hPv, hok, -, hr⟩ :=
      IsaWitness.Release.Export.KitStp.stpPre_case_run x _ (hshape d' hd' c' hc') sX hb0 hsp0 hl0 hpure
        (fun st t => t.regs = st.regs)
        (fun st D h1 h2 => by
          obtain ⟨hW, hal2⟩ := hr0 st D h1 h2
          obtain ⟨t', hrun, hpost⟩ := IsaWitness.Release.Export.KitStore.writePCallHalf_post hW rfl rfl hal2
            (IsaWitness.Release.Export.KitStp.stpData x.Rt x.Rt2 st.regs)
          refine ⟨t', ?_, (hpost.1 : t'.regs = st.regs)⟩
          rw [← h1]
          exact hrun)
    refine ⟨t, hok, ?_⟩
    rw [hr, (IsaWitness.Release.Export.KitStp.stpRegs_frame _ _ _ _).2.2, hPv, est]
    exact IsaWitness.Release.Export.CardMemArm.reach_el0 hS4 H hre
  obtain ⟨hcs, _, harm⟩ := hform
  rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
  · exact runK d hd cs hcs
  · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
    rw [hok] at herr
    cases herr
end Runs

/-- The registers after `stp Xt, Xt2, [Xn|SP, #imm]!`, and the 16 bytes that it plans to write, if the address is a multiple of 8. -/
theorem stpPreHalf_gpr
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
    (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
        some W →
      ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv s c0 acc)
    (hcyc : InstrCycle real inv s t) (hs0 : s.regs.PSTATE.EL = 0#2)
    (w : BitVec 32)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    (hcf : classifyForm w = some Forms.LoadStore.StpPre.form)
    (x : Forms.LoadStore.StpPre.Fields) (hx : Forms.LoadStore.StpPre.encode x = w)
    (hsf : x.sf = 1#1) (hov : Forms.LoadStore.StpPre.ovST x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hready : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs)
          } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set
          Forms.LoadStore.StpPre.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      IsaWitness.Forms.Impl.LdstKit.bigEnd (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex
          s0.regs) = false ∧
      ∀ (st : State) (D : AccessDescriptor),
        st.regs = Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs →
        st.mem = s0.mem →
        IsaWitness.Std.Leak.WriteReady st
          (baseVal x.Rn st.regs + Forms.LoadStore.StpPre.offset x)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false
            (Forms.LoadStore.StpPre.tc x) D st.regs)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true false ∧
        isAligned (baseVal x.Rn st.regs + Forms.LoadStore.StpPre.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 / 2) = true)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (st t1 : State),
      PlannedWritePost st (baseVal x.Rn s.regs + Forms.LoadStore.StpPre.offset x)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 x.Rt s.regs)
          (IsaWitness.Forms.Impl.LdstKit.storeData 64 x.Rt2 s.regs)) t1 ∧
      t.mem = t1.mem ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.regs.gpr = (if x.Rn.toNat ≠ 31 then s.regs.gpr.setIfInBounds x.Rn.toNat
          (baseVal x.Rn s.regs + Forms.LoadStore.StpPre.offset x) else s.regs.gpr) ∧
      t.regs.SP_EL0 = (if x.Rn.toNat = 31 then
          baseVal x.Rn s.regs + Forms.LoadStore.StpPre.offset x else s.regs.SP_EL0) := by
  obtain ⟨sExec, st, t1, hp, est, mst, ⟨hPv, hbe⟩, hmt, hpc, ha⟩ :=
    stpPre_step I hI hCL hS4 hP hClean hDraws H hcyc hs0 w hfw hcf x hx hsf hov hpure
      (fun st t => PlannedWritePost st (baseVal x.Rn st.regs + Forms.LoadStore.StpPre.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) (stpData x.Rt x.Rt2 st.regs) t ∧
        IsaWitness.Forms.Impl.LdstKit.bigEnd st.regs = false)
      (fun s0 hr => by
        obtain ⟨hb, hsp, hl, hbe, hc⟩ := hready s0 hr
        refine ⟨hb, hsp, hl, fun st D e m => ?_⟩
        obtain ⟨hW, hal2⟩ := hc st D e m
        obtain ⟨t', hrun, hpost⟩ := IsaWitness.Release.Export.KitStore.writePCallHalf_post hW rfl rfl hal2 _
        refine ⟨t', ?_, hpost, by rw [e]; exact hbe⟩
        rw [← e]
        exact hrun)
      (fun st t hpost => by rw [hpost.1.1]; exact ⟨rfl, rfl, rfl⟩)
      InstrFrame.endFp hend
  have hg : sExec.regs.gpr = s.regs.gpr := gpr_of_projRegs hp
  have hspE : sExec.regs.SP_EL0 = s.regs.SP_EL0 := by
    simpa [projRegs] using congrArg UserRegs.sp hp
  have hbase : baseVal x.Rn st.regs = baseVal x.Rn s.regs := by
    rw [est, baseVal_see]; exact baseVal_congr _ hg hspE
  have hsg : st.regs.gpr = s.regs.gpr := by rw [est, see_gpr, hg]
  have hdata : stpData x.Rt x.Rt2 st.regs = stpLE
      (IsaWitness.Forms.Impl.LdstKit.storeData 64 x.Rt s.regs)
      (IsaWitness.Forms.Impl.LdstKit.storeData 64 x.Rt2 s.regs) := by
    rw [stpData_le _ _ _ hbe, storeData_congr 64 x.Rt hsg, storeData_congr 64 x.Rt2 hsg]
  have hsee : ∀ r : Regs, (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex r).SP_EL0 =
      r.SP_EL0 := fun _ => rfl
  refine ⟨st, t1, hbase ▸ hdata ▸ hPv, hmt, hpc, ?_, ?_⟩
  · rw [gpr_of_endAgree ha, stpRegs_gpr, hPv.1, est, see_gpr, hg, baseVal_see,
      baseVal_congr _ hg hspE]
    simp only [true_and]
  · rw [(IsaWitness.Release.Export.KitL1.kept_of_endAgree ha).1, stpRegs_sp, hPv.1, est,
      baseVal_see, baseVal_congr _ hg hspE, hsee, hspE]
    simp only [true_and]

/-- The memory after `stp Xt, Xt2, [Xn|SP, #imm]!`, if the address is a multiple of 8. -/
theorem stpPreHalf_mem
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
    (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
        some W →
      ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv s c0 acc)
    (hcyc : InstrCycle real inv s t)
    (w : BitVec 32)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    (hcf : classifyForm w = some Forms.LoadStore.StpPre.form)
    (x : Forms.LoadStore.StpPre.Fields) (hx : Forms.LoadStore.StpPre.encode x = w)
    (hsf : x.sf = 1#1) (hov : Forms.LoadStore.StpPre.ovST x = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hready : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs :=
        (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs) } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad
        (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      ∀ (st : State) (D : AccessDescriptor),
        st.regs = Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs →
        st.mem = s0.mem →
        IsaWitness.Std.Leak.WriteReady st
          (baseVal x.Rn st.regs + Forms.LoadStore.StpPre.offset x)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false
            (Forms.LoadStore.StpPre.tc x) D st.regs)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true false ∧
        isAligned (baseVal x.Rn st.regs + Forms.LoadStore.StpPre.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 / 2) = true)
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (sExec st t1 sMid : State),
      (∃ sF drawn, ReachExec s sF sExec drawn w) ∧ projRegs sExec = projRegs s ∧
      st.regs = Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex sExec.regs ∧
      st.mem = sExec.mem ∧
      PlannedWritePost st (baseVal x.Rn st.regs + Forms.LoadStore.StpPre.offset x)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) (stpData x.Rt x.Rt2 st.regs) t1 ∧
      sMid.mem = t1.mem ∧
      sMid.regs = stpRegs x.Rn true (baseVal x.Rn
        (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex sExec.regs) +
          Forms.LoadStore.StpPre.offset x) t1.regs ∧ EndOfInstructionPost sMid t ∧
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs := by
  refine stpPre_instr I hI hCL hS4 hP hClean hDraws H hcyc w hfw hcf x hx hsf hov hpure _
    (fun s0 hr => ⟨(hready s0 hr).1, (hready s0 hr).2.1, (hready s0 hr).2.2.1,
      fun st D est mst => ?_⟩) endFp hend
  obtain ⟨hW, hal2⟩ := (hready s0 hr).2.2.2 st D est mst
  obtain ⟨t', hrun, hpost⟩ := IsaWitness.Release.Export.KitStore.writePCallHalf_post hW rfl rfl hal2 _
  refine ⟨t', ?_, hpost⟩
  rw [← est]
  exact hrun

end IsaWitness.Release.Export.KitStpPreHalf
