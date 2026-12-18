/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.RC.FreeCall
public import IsaWitness.Release.Function.IsCanonical.Main.AllocCall
public import IsaWitness.Release.Function.IsCanonical.SegB.LessCall
public import IsaWitness.Release.Export.KitBranchFrame
public import IsaWitness.Release.Function.IsCanonical.Card.St

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.Function.IsCanonical
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary.Alloc (raw_of)
set_option linter.unusedSectionVars false
set_option autoImplicit false


open IsaWitness.Std.Cycle.Call IsaWitness.Std.UserView.Abi
open IsaWitness.Release.Export.UserCallView (userCallView)

section HM
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable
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
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  [IsaWitness.ModelIface.Step.S3Undef.Facts] [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  {real : Type} [SailReal real] [SailReal.Laws real]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws



open Card
omit hCL hS4 hP hClean hDraws in
private theorem tls {s t : State} (h : Agree sysLocs (seeReset s).regs (seeReset t).regs) :
    (userCallView t).tpidr = (userCallView s).tpidr := by
  have hc := h (.bBitVec_64 .TPIDR_EL0) (List.mem_append_right _ (by simp))
  have eq := congrArg (fun r => r.bank_BitVec_64 .TPIDR_EL0) hc
  exact eq.symm

namespace Main

theorem blFactsTls (e : Ent) (hok : e.Ok) (s0 t u : State) (hpc : t.regs._PC = e.pcAt 23)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 23 t)
    (hc : InstrCycle real invF (seeReset t) u) :
    u.regs._PC = allocAt e ∧ u.regs.SP_EL0 = e.sp - 64#64 ∧
    u.regs.gpr = (e.gAt 23).set 30 (e.pcAt 23 + 4#64) (by decide) ∧
    (userCallView u).tpidr = (userCallView s0).tpidr ∧
    (∀ x, KitMem.Untagged x → (userCallView u).toView.mem x = e.viewAt 23 x) := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, -, hsite, -⟩ := id hR
  have htgt : IsaWitness.Forms.Impl.Forms.Branch.BL.target x25 (seeReset t).regs = allocAt e := by
    show t.regs._PC + _ = _
    rw [hpc, show e.pcAt 23 = e.pc0 + BitVec.ofNat 64 100 from rfl, BitVec.add_assoc]
    exact congrArg (e.pc0 + ·) (by decide +kernel)
  have hlow : (IsaWitness.Forms.Impl.Forms.Branch.BL.target x25 (seeReset t).regs).toNat <
      2 ^ 55 := by
    rw [htgt, allocAt_toNat e hok]
    have := e.pc0_bound hok
    have : codeLen = 228 := rfl
    omega
  have hend := kit_hend_of (w := words 23) H hcs hWR hRS hc.1
  obtain ⟨hp, hg, -, sExec, ⟨sF, drawn, reach⟩, hm⟩ :=
    KitBranch.bl_gpr_K I hI hCL hS4 hP hClean hDraws H hc H.ready.el0
      (words 23) hf (by decide +kernel) x25 enc_25 hsite hlow hend
  obtain ⟨_, _, _, B⟩ := start_of_ready I hI invF words Site 23 t hR
  have raw := raw_of B (SvebM1b.formAvoidsOkPL_append_left hav_25) hc
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B raw hc
  have hv : ∀ x, KitMem.Untagged x → (userCallView u).toView.mem x = e.viewAt 23 x :=
    fun x hx => (Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg x).trans (hInv.view x hx)
  have hg' : u.regs.gpr = (e.gAt 23).set 30 (t.regs._PC + 4#64) (by decide) := by
    rw [← hInv.gpr]
    exact hg
  have hkept := KitBranch.bl_userV1_K I hI hCL hS4 hP hClean hDraws H hc H.ready.el0
    (words 23) hf (by decide +kernel) x25 enc_25 hsite hend
  rw [hpc] at hg'
  exact ⟨hp.trans htgt, hkept.1.1.trans hInv.sp, hg',
    hkept.2.2.2.2.1.trans (tls hInv.sys), hv⟩

theorem blFacts (e : Ent) (hok : e.Ok) (s0 t u : State) (hpc : t.regs._PC = e.pcAt 23)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 23 t)
    (hc : InstrCycle real invF (seeReset t) u) :
    u.regs._PC = allocAt e ∧ u.regs.SP_EL0 = e.sp - 64#64 ∧
    u.regs.gpr = (e.gAt 23).set 30 (e.pcAt 23 + 4#64) (by decide) ∧
    (∀ x, KitMem.Untagged x → (userCallView u).toView.mem x = e.viewAt 23 x) := by
  obtain ⟨hp, hs, hg, -, hv⟩ := blFactsTls I hI hCL hS4 hP hClean hDraws
    e hok s0 t u hpc hT hc
  exact ⟨hp, hs, hg, hv⟩

theorem callEnd (e : Ent) (hok : e.Ok) (s0 : State) {R : MapRef} {lb : BitVec 64}
    {imgs : List (BitVec 64 × Nat × (Nat → BitVec 8))} (s : CardSt (real := real) R lb imgs)
    (hpc : s.1.regs._PC = e.pcAt 23)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 23 s.1)
    {σ : Type} {content : CardSt (real := real) R lb imgs → VA → Option (BitVec 8)}
    {KW : VA → Prop} {Resv : CallViewW → Nat → Prop}
    {Terminal : CardSt (real := real) R lb imgs → Prop}
    {calls : List (VA × Σ σ : Type, CallContractW σ)} {C : CallContractW σ} {g : σ}
    (hS : SatisfiesSafeW cardStep cardProj content KW Resv Terminal (allocAt e) C)
    (hres : ∀ u, InstrCycle real invF (seeReset s.1) u → Resv (userCallView u) C.stack)
    (hpre : ∀ u, InstrCycle real invF (seeReset s.1) u → C.pre (userCallView u) g)
    (mem : (allocAt e, ⟨σ, C⟩) ∈ calls)
    (t : CardSt (real := real) R lb imgs)
    (step : StepWithCallsW cardStep cardProj Terminal calls s t) :
    Terminal t ∨ ((cardProj t).pc = e.pcAt 23 + 4 ∧
      ∃ u, cardStep s u ∧ ReturnFactsW cardProj content KW C u g t) := by
  rcases allocCall I hI hCL hS4 hP hClean hDraws e hok
    s0 s hpc hT hS hres hpre t step with ⟨cycle, no⟩ | term | ⟨pc, u, su, -, post⟩
  · have hp := (blFacts I hI hCL hS4 hP hClean hDraws e hok
      s0 s.1 t.1 hpc hT cycle).1
    exact (no ⟨_, ⟨σ, C⟩, blTarget_alloc e s.1 hT.1.code hpc, mem, hp⟩).elim
  · exact .inl term
  · exact .inr ⟨pc.trans (congrArg (· + 4#64) hpc), u, su, post⟩

end Main

namespace SegB

theorem blFactsTls (e : Ent) (hok : e.Ok) (s0 t u : State) (hpc : t.regs._PC = e.pcAt 9)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 9 t)
    (hc : InstrCycle real invF (seeReset t) u) :
    u.regs._PC = lessAt e ∧ u.regs.SP_EL0 = e.sp ∧
    u.regs.gpr = (e.gAt 9).set 30 (e.pcAt 9 + 4#64) (by decide) ∧
    (userCallView u).tpidr = (userCallView s0).tpidr ∧
    (∀ x, KitMem.Untagged x → (userCallView u).toView.mem x = e.viewAt 9 x) := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, -, hsite, -⟩ := id hR
  have htgt : IsaWitness.Forms.Impl.Forms.Branch.BL.target x35 (seeReset t).regs = lessAt e := by
    show t.regs._PC + _ = _
    rw [hpc, show e.pcAt 9 = e.pc0 + BitVec.ofNat 64 140 from rfl, BitVec.add_assoc]
    exact congrArg (e.pc0 + ·) (by decide +kernel)
  have hlow : (IsaWitness.Forms.Impl.Forms.Branch.BL.target x35 (seeReset t).regs).toNat <
      2 ^ 55 := by
    rw [htgt, lessAt_toNat e hok]
    have := e.pc0_bound hok
    have : codeLen = 228 := rfl
    omega
  have hend := kit_hend_of (w := words 9) H hcs hWR hRS hc.1
  obtain ⟨hp, hg, -, sExec, ⟨sF, drawn, reach⟩, hm⟩ :=
    KitBranch.bl_gpr_K I hI hCL hS4 hP hClean hDraws H hc H.ready.el0
      (words 9) hf (by decide +kernel) x35 enc_35 hsite hlow hend
  obtain ⟨_, _, _, B⟩ := start_of_ready I hI invF words Site 9 t hR
  have raw := raw_of B (SvebM1b.formAvoidsOkPL_append_left hav_35) hc
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B raw hc
  have hv : ∀ x, KitMem.Untagged x → (userCallView u).toView.mem x = e.viewAt 9 x :=
    fun x hx => (Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg x).trans (hInv.view x hx)
  have hg' : u.regs.gpr = (e.gAt 9).set 30 (t.regs._PC + 4#64) (by decide) := by
    rw [← hInv.gpr]
    exact hg
  have hkept := KitBranch.bl_userV1_K I hI hCL hS4 hP hClean hDraws H hc H.ready.el0
    (words 9) hf (by decide +kernel) x35 enc_35 hsite hend
  rw [hpc] at hg'
  exact ⟨hp.trans htgt, hkept.1.1.trans hInv.sp, hg',
    hkept.2.2.2.2.1.trans (tls hInv.sys), hv⟩

theorem blFacts (e : Ent) (hok : e.Ok) (s0 t u : State) (hpc : t.regs._PC = e.pcAt 9)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 9 t)
    (hc : InstrCycle real invF (seeReset t) u) :
    u.regs._PC = lessAt e ∧ u.regs.SP_EL0 = e.sp ∧
    u.regs.gpr = (e.gAt 9).set 30 (e.pcAt 9 + 4#64) (by decide) ∧
    (∀ x, KitMem.Untagged x → (userCallView u).toView.mem x = e.viewAt 9 x) := by
  obtain ⟨hp, hs, hg, -, hv⟩ := blFactsTls I hI hCL hS4 hP hClean hDraws
    e hok s0 t u hpc hT hc
  exact ⟨hp, hs, hg, hv⟩

theorem callEnd (e : Ent) (hok : e.Ok) (hspAl : e.sp.toNat % 16 = 0)
    (s0 : State) {R : MapRef} {lb : BitVec 64}
    {imgs : List (BitVec 64 × Nat × (Nat → BitVec 8))} (s : CardSt (real := real) R lb imgs)
    (hpc : s.1.regs._PC = e.pcAt 9)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 9 s.1)
    {σ : Type} {content : CardSt (real := real) R lb imgs → VA → Option (BitVec 8)}
    {KW : VA → Prop} {Resv : CallViewW → Nat → Prop}
    {Terminal : CardSt (real := real) R lb imgs → Prop}
    {calls : List (VA × Σ σ : Type, CallContractW σ)} {C : CallContractW σ} {g : σ}
    (hS : SatisfiesSafeW cardStep cardProj content KW Resv Terminal (lessAt e) C)
    (hres : ∀ u, InstrCycle real invF (seeReset s.1) u → Resv (userCallView u) C.stack)
    (hpre : ∀ u, InstrCycle real invF (seeReset s.1) u → C.pre (userCallView u) g)
    (mem : (lessAt e, ⟨σ, C⟩) ∈ calls)
    (t : CardSt (real := real) R lb imgs)
    (step : StepWithCallsW cardStep cardProj Terminal calls s t) :
    Terminal t ∨ ((cardProj t).pc = e.pcAt 9 + 4 ∧
      ∃ u, cardStep s u ∧ ReturnFactsW cardProj content KW C u g t) := by
  rcases lessCall I hI hCL hS4 hP hClean hDraws e hok hspAl
    s0 s hpc hT hS hres hpre t step with ⟨cycle, no⟩ | term | ⟨pc, u, su, -, post⟩
  · have hp := (blFacts I hI hCL hS4 hP hClean hDraws e hok
      s0 s.1 t.1 hpc hT cycle).1
    exact (no ⟨_, ⟨σ, C⟩, blTarget_less e s.1 hT.1.code hpc, mem, hp⟩).elim
  · exact .inl term
  · exact .inr ⟨pc.trans (congrArg (· + 4#64) hpc), u, su, post⟩

end SegB

namespace RC

theorem blFactsTls (e : Ent) (hok : e.Ok) (s0 t u : State) (hpc : t.regs._PC = e.pcAt 5)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 5 t)
    (hfree : e.b.toNat + 0x2e535c < 2 ^ 55)
    (hc : InstrCycle real invF (seeReset t) u) :
    u.regs._PC = freeAt e ∧ u.regs.SP_EL0 = e.sp ∧
    u.regs.gpr = (e.gAt 5).set 30 (e.pcAt 5 + 4#64) (by decide) ∧
    (userCallView u).tpidr = (userCallView s0).tpidr ∧
    (∀ x, KitMem.Untagged x → (userCallView u).toView.mem x = e.viewAt 5 x) := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, -, hsite, -⟩ := id hR
  have htgt : IsaWitness.Forms.Impl.Forms.Branch.BL.target x41 (seeReset t).regs = freeAt e := by
    show t.regs._PC + _ = _
    rw [hpc, show e.pcAt 5 = e.pc0 + BitVec.ofNat 64 164 from rfl, BitVec.add_assoc]
    exact congrArg (e.pc0 + ·) (by decide +kernel)
  have hlow : (IsaWitness.Forms.Impl.Forms.Branch.BL.target x41 (seeReset t).regs).toNat <
      2 ^ 55 := by
    rw [htgt, freeAt_toNat e hok]
    have := e.pc0_bound hok
    have : codeLen = 228 := rfl
    omega
  have hend := kit_hend_of (w := words 5) H hcs hWR hRS hc.1
  obtain ⟨hp, hg, -, sExec, ⟨sF, drawn, reach⟩, hm⟩ :=
    KitBranch.bl_gpr_K I hI hCL hS4 hP hClean hDraws H hc H.ready.el0
      (words 5) hf (by decide +kernel) x41 enc_41 hsite hlow hend
  obtain ⟨_, _, _, B⟩ := start_of_ready I hI invF words Site 5 t hR
  have raw := raw_of B (SvebM1b.formAvoidsOkPL_append_left hav_41) hc
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B raw hc
  have hv : ∀ x, KitMem.Untagged x → (userCallView u).toView.mem x = e.viewAt 5 x :=
    fun x hx => (Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg x).trans (hInv.view x hx)
  have hg' : u.regs.gpr = (e.gAt 5).set 30 (t.regs._PC + 4#64) (by decide) := by
    rw [← hInv.gpr]
    exact hg
  have hkept := KitBranch.bl_userV1_K I hI hCL hS4 hP hClean hDraws H hc H.ready.el0
    (words 5) hf (by decide +kernel) x41 enc_41 hsite hend
  rw [hpc] at hg'
  exact ⟨hp.trans htgt, hkept.1.1.trans hInv.sp, hg',
    hkept.2.2.2.2.1.trans (tls hInv.sys), hv⟩

theorem blFacts (e : Ent) (hok : e.Ok) (s0 t u : State) (hpc : t.regs._PC = e.pcAt 5)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 5 t)
    (hfree : e.b.toNat + 0x2e535c < 2 ^ 55)
    (hc : InstrCycle real invF (seeReset t) u) :
    u.regs._PC = freeAt e ∧ u.regs.SP_EL0 = e.sp ∧
    u.regs.gpr = (e.gAt 5).set 30 (e.pcAt 5 + 4#64) (by decide) ∧
    (∀ x, KitMem.Untagged x → (userCallView u).toView.mem x = e.viewAt 5 x) := by
  obtain ⟨hp, hs, hg, -, hv⟩ := blFactsTls I hI hCL hS4 hP hClean hDraws
    e hok s0 t u hpc hT hfree hc
  exact ⟨hp, hs, hg, hv⟩

theorem callEnd (e : Ent) (hok : e.Ok) (hfree : e.b.toNat + 0x2e535c < 2 ^ 55)
    (hspAl : e.sp.toNat % 16 = 0)
    (s0 : State) {R : MapRef} {lb : BitVec 64}
    {imgs : List (BitVec 64 × Nat × (Nat → BitVec 8))} (s : CardSt (real := real) R lb imgs)
    (hpc : s.1.regs._PC = e.pcAt 5)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 5 s.1)
    {σ : Type} {content : CardSt (real := real) R lb imgs → VA → Option (BitVec 8)}
    {KW : VA → Prop} {Resv : CallViewW → Nat → Prop}
    {Terminal : CardSt (real := real) R lb imgs → Prop}
    {calls : List (VA × Σ σ : Type, CallContractW σ)} {C : CallContractW σ} {g : σ}
    (hS : SatisfiesSafeW cardStep cardProj content KW Resv Terminal (freeAt e) C)
    (hres : ∀ u, InstrCycle real invF (seeReset s.1) u → Resv (userCallView u) C.stack)
    (hpre : ∀ u, InstrCycle real invF (seeReset s.1) u → C.pre (userCallView u) g)
    (mem : (freeAt e, ⟨σ, C⟩) ∈ calls)
    (t : CardSt (real := real) R lb imgs)
    (step : StepWithCallsW cardStep cardProj Terminal calls s t) :
    Terminal t ∨ ((cardProj t).pc = e.pcAt 5 + 4 ∧
      ∃ u, cardStep s u ∧ ReturnFactsW cardProj content KW C u g t) := by
  rcases freeCall I hI hCL hS4 hP hClean hDraws e hok hfree hspAl
    s0 s hpc hT hS hres hpre t step with ⟨cycle, no⟩ | term | ⟨pc, u, su, -, post⟩
  · have hp := (blFacts I hI hCL hS4 hP hClean hDraws e hok
      s0 s.1 t.1 hpc hT hfree cycle).1
    exact (no ⟨_, ⟨σ, C⟩, blTarget_free e s.1 hT.1.code hpc, mem, hp⟩).elim
  · exact .inl term
  · exact .inr ⟨pc.trans (congrArg (· + 4#64) hpc), u, su, post⟩

end RC

end HM
end IsaWitness.Release.Function.IsCanonical
