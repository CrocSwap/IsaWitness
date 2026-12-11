/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.Branch.GcsPlan
public import IsaWitness.Std.Kit.Memory.Internal.GcsPush
public import IsaWitness.Std.Forms.Branch.ImmediateDecode
public import IsaWitness.Std.Forms.Branch.BL.Defs
import all IsaWitness.Std.Forms.Branch.BL.Defs

@[expose] public section

/-! Exact A64 direct immediate branch with link. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.Memory

namespace IsaWitness.Std.Forms.Branch.BL

set_option autoImplicit false
set_option maxRecDepth 2048

theorem linkFrames (address : BitVec 64) :
    Footprint.Frames [.gpr 30] (Register.R30.set address) := by
  intro r
  change { r with gpr := (r.gpr.set 30 address).set 30 r.gpr[30] } = r
  simp

def linkAndBranch (imm : BitVec 26) : Prog :=
  .peek returnAddress (fun address =>
    .setRegs (fun _ => Register.R30.set address) [.gpr 30] (fun _ => linkFrames address) <|
      .peek (target imm) fun addr => branchProg addr .BranchType_DIRCALL false)

def program (imm : BitVec 26) : Prog :=
  .skip gcsPushSites (testRegs gcsPushAt (pushRecord (linkAndBranch imm)) (linkAndBranch imm))

private theorem gcsGateReads_mem : ∀ l ∈ gcsGateReads, l ∈ reads := by
  decide

private theorem returnAddress_reads : ReadsRegs reads returnAddress := by
  intro r r' h
  exact congrArg (fun pc => BitVec.addInt pc 4) (agree_PC h (by decide))

private theorem linkAndBranch_reads (imm : BitVec 26) : (linkAndBranch imm).Reads reads := by
  apply Prog.Reads.peek returnAddress_reads
  intro address
  apply Prog.Reads.setRegs
  · intro s s' r r' _ _ l hm
    simp only [List.mem_singleton] at hm
    subst l
    change { r' with gpr := (r'.gpr.set 30 address).set 30 (r.gpr.set 30 address)[30] } =
      { r' with gpr := r'.gpr.set 30 address }
    simp
  · apply Prog.Reads.peek
    · intro r r' h
      exact congrArg (fun pc => pc + sign_extend (imm +++ 0#2) 64) (agree_PC h (by decide))
    · intro addr
      exact branchProg_reads (fun l hl => List.mem_append_right _ hl) addr _ _

def exec : BtiStep.ExecSpec (BitVec 26) where
  prog := program
  reads
  prog_reads := by
    intro imm
    apply Prog.Reads.skip (fun _ _ => gcsSitesAgree gcsGateReads_mem)
    apply testRegs_reads (fun _ _ => gcsRunAgree gcsGateReads_mem)
    · exact .peek returnAddress_reads (fun _ => .call (fun _ _ _ => rfl) (fun _ => linkAndBranch_reads imm))
    · exact linkAndBranch_reads imm
  bti_reads := fun _ hl => List.mem_append_left _ (List.mem_append_left _ hl)

theorem pushRecordConfig (value : BitVec 64) (s t : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (run : AddGCSRecord value s = .ok () t) : ReadyBtiStep.ExecutionConfig t.regs := by
  have frame := addGcsConfigFrame value s () t run
  simp only [callConfig, Prod.mk.injEq] at frame
  obtain ⟨hel, ha64, hf, hSve, hSme⟩ := frame
  have fc := featureAt_congr hf
  refine ⟨hel.trans cfg.el0, ha64.trans cfg.aarch64, (fc _).trans cfg.aa64el0, ?_, ?_⟩
  · simpa only [noAArch32Above, fc] using cfg.noAArch32Above
  · simpa only [ImplementationParametersWellFormed, maximumNonStreamingVectorLength, fc, hSve, hSme]
      using cfg.implementationParameters

theorem linkTail_run (imm : BitVec 26) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    linkTail imm s = (linkAndBranch imm).run s := by
  let linked := { s with regs := Register.R30.set (returnAddress s.regs) s.regs }
  have cfg' : ReadyBtiStep.ExecutionConfig linked.regs :=
    ⟨cfg.el0, cfg.aarch64, cfg.aa64el0, cfg.noAArch32Above, cfg.implementationParameters⟩
  simp only [linkAndBranch, Prog.run_peek, Prog.run_setRegs]
  rw [branchProg_run _ _ _ linked cfg']
  rfl

-- CORE: the exact GCS subcall may change state and may fail. The link register and target
-- use the PC at its successful return, while the pushed address uses the PC before the call.
theorem exec_eq : ReadyBtiStep.ExecEq body exec := by
  intro imm s cfg
  change body imm s = (program imm).run s
  let t := BtiStep.bumpsState (gcsPushSites s.regs) s
  have ht : t.regs = s.regs := BtiStep.bumpsState_regs _ _
  have cfg' : ReadyBtiStep.ExecutionConfig t.regs := ht ▸ cfg
  have hGuard : gcsPushGuard s = .ok (gcsPushAt s.regs) t := gcsPushPlan s cfg
  have hModel : body imm s =
      (do
        let check ← gcsPushGuard
        if check then
          let pc ← PC_read ()
          AddGCSRecord (BitVec.addInt pc 4)
        linkTail imm : SailM Unit) s := by
    let writeLink : SailM Unit := do let pc ← PC_read (); X_set 30 64 (BitVec.addInt pc 4)
    let takeBranch : SailM Unit := do
      let pc ← PC_read ()
      BranchTo (pc + sign_extend (imm +++ 0#2) 64) .BranchType_DIRCALL false
    let push : SailM Unit := do let pc ← PC_read (); AddGCSRecord (BitVec.addInt pc 4)
    simp only [body, execute_aarch64_instrs_branch_unconditional_immediate,
      show (BranchType.BranchType_DIRCALL == BranchType.BranchType_DIRCALL) = true by rfl]
    change ((do
      let check ← gcsPushGuard
      if check then push
      writeLink : SailM Unit) >>= fun _ => takeBranch) s = _
    simp only [bind, EStateM.bind]
    cases h : gcsPushGuard s with
    | error => rfl
    | ok check u =>
      cases check
      · rfl
      · simp only [↓reduceIte, EStateM.bind]
        cases hp : push u with
        | error e v =>
          change AddGCSRecord (BitVec.addInt (Register._PC.get u.regs) 4) u = .error e v at hp
          simp only [PC_read, PreSail.readReg_apply, hp]
        | ok a v =>
          cases a
          change AddGCSRecord (BitVec.addInt (Register._PC.get u.regs) 4) u = .ok () v at hp
          simp only [PC_read, PreSail.readReg_apply, hp]
          simp only [writeLink, takeBranch, linkTail, bind, EStateM.bind, PC_read, PreSail.readReg_apply]
  rw [hModel]
  simp only [program, Prog.run_skip, Prog.run_test, testRegs, skipState,
    bind, EStateM.bind, hGuard]
  change _ = if gcsPushAt t.regs = true then (pushRecord (linkAndBranch imm)).run t
    else (linkAndBranch imm).run t
  rw [ht]
  cases hg : gcsPushAt s.regs
  · simp only [Bool.false_eq_true, ↓reduceIte, linkTail_run _ _ cfg']
  · simp only [↓reduceIte, Prog.run_peek, Prog.run_call, pushRecord,
      gcsPush_run, PC_read, EStateM.bind, PreSail.readReg_apply, returnAddress]
    cases hp : AddGCSRecord (BitVec.addInt t.regs._PC 4) t with
    | error e v =>
      change AddGCSRecord (BitVec.addInt (Register._PC.get t.regs) 4) t = .error e v at hp
      simp only [hp]
    | ok u v =>
      cases u
      change AddGCSRecord (BitVec.addInt (Register._PC.get t.regs) 4) t = .ok () v at hp
      simp only [hp]
      exact linkTail_run imm v (pushRecordConfig _ _ _ cfg' hp)

theorem decode_eq : RangedBtiStep.DecodeEq encode body form [] := by
  intro real _ imm pc s ready
  rw [(bindingBL imm).dispatch real pc s (BtiStep.ready_see form s ready)]
  rfl

noncomputable def spec : FormSpec form :=
  BtiStep.spec exec [] encode (immediate_mask true) (immediate_injective true)
    (fun word h _ => immediate_onto true word h) (by decide) rfl

theorem step : StepTheorem spec := ReadyBtiStep.spec_step decode_eq exec_eq

#isaw_lint spec

end IsaWitness.Std.Forms.Branch.BL
