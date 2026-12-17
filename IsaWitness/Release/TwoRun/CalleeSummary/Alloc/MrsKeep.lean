/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Site
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.MrsFrame
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.FrameRun
public import IsaWitness.Release.Export.KitL1Step
@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Release.Export IsaWitness.Release.Export.SvebM1b
open IsaWitness.Forms.System.Missing11 IsaWitness.Release.KeyedSys
open IsaWitness.ModelIface.Model IsaWitness.Forms IsaWitness.Forms.Impl
open IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open ArmFull.Functions IsaWitness.Std.Regime

namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Release.TwoRun.CalleeSummary.Step
open IsaWitness.Release.Export
set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsaWitness.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export.CycleKeepsUser
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts
  (agree_trans agree_of_restore)

theorem mrsKeep {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
    [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv s c0 acc)
    (w : BitVec 32)
    (hcf : classifyForm w = some Mrs.form)
    (rt : BitVec 5) (hx : Mrs.encode (tpidrFields rt) = w)
    (hbti : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      ∀ s' : State, s'.regs = Register.SEE.set Mrs.form.seeIndex s0.regs → btiFault s' = false)
    (hFgt : FgtTpidrOff s.regs)
    {t : State} (hc : InstrCycle real inv s t)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
        Agree [l] sMid.regs t.regs) :
    t.regs.SP_EL0 = s.regs.SP_EL0 ∧
    t.regs.bank_BitVec_64 .TPIDR_EL0 = s.regs.bank_BitVec_64 .TPIDR_EL0 ∧
    t.regs.bank_BitVec_64 .TPIDRRO_EL0 = s.regs.bank_BitVec_64 .TPIDRRO_EL0 := by
  obtain ⟨_, hout, hnexc, _⟩ := hc
  cases hout with
  | exc cls h => exact absurd h (hnexc cls)
  | instr w' sFetch sX sExec sMid d cs hform hfetch hexec hmid hendp _ =>
    have ew := hfw w' sFetch hfetch
    subst w'
    obtain ⟨sF, drawn, reach⟩ := hexec
    obtain ⟨u, ok, -, eq⟩ := mrsTpidr_exec I hI hS4 H w hcf rt hx hbti hFgt reach hform
    have e : (cs.prog real d.fields).run sExec = .ok () sMid := by
      rcases hmid with h | ⟨h, _⟩
      · exact h
      · rw [ok] at h; cases h
    have last := hend sX sExec sMid d cs hform ⟨sF, drawn, reach⟩ e
    rw [ok] at e
    cases e
    have a := KitL1.kept_of_endAgree last
    rw [eq] at a
    have ag : Agree [.field .SP_EL0, .bBitVec_64 .TPIDR_EL0, .bBitVec_64 .TPIDRRO_EL0]
        s.regs sX.regs := InstrFrame.reachExec_agree (by decide) hS4 (reachFetchHyp H) reach
    refine ⟨a.1.trans ?_, a.2.2.2.2.1.trans ?_, a.2.2.2.2.2.trans ?_⟩
    · have := congrArg Regs.SP_EL0 (ag (.field .SP_EL0) (by decide))
      simpa [Loc.copy] using this.symm
    · have := congrArg (fun r : Regs => r.bank_BitVec_64 .TPIDR_EL0)
        (ag (.bBitVec_64 .TPIDR_EL0) (by decide))
      simpa [Loc.copy] using this.symm
    · have := congrArg (fun r : Regs => r.bank_BitVec_64 .TPIDRRO_EL0)
        (ag (.bBitVec_64 .TPIDRRO_EL0) (by decide))
      simpa [Loc.copy] using this.symm

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
