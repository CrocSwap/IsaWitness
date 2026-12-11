/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.Branch.GcsPlan
public import IsaWitness.Std.Forms.Branch.CompareCore
public import IsaWitness.Std.Arch.Memory.Internal.GcsPop
public import IsaWitness.Std.Forms.Branch.ReturnCore.Defs
import all IsaWitness.Std.Forms.Branch.ReturnCore.Defs

@[expose] public section

/-! The EL0 return path, conditional GCS pop and ordered branch tail. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.Memory

namespace IsaWitness.Std.Forms.Branch.Return

set_option autoImplicit false
set_option maxRecDepth 2048

private theorem bTypeFrame :
    Footprint.Frames [.field .BTypeNext] (Register.BTypeNext.set 0#2) := by
  intro r
  cases r
  rfl

def tail (target : BitVec 64) : Prog :=
  .setRegs (fun _ => Register.BTypeNext.set 0#2) [.field .BTypeNext] (fun _ => by exact bTypeFrame)
    (branchProg target .BranchType_RET false)

def targetCheck (target : BitVec 64) (kind : GCSInstruction := .GCSInstType_PRET) : Prog :=
  .skip gcsPushSites <| testRegs gcsPushAt
    (.call (fun _ => .mem (.gcsPop target kind)) (fun addr => advanceEl0Gcs (tail addr)))
    (tail target)

def program (rn : BitVec 5) : Prog :=
  .bump 4004 (.peek (Compare.gprValue rn.toNat) (fun target => targetCheck target))

private theorem gcsGateReads_mem : ∀ l ∈ gcsGateReads, l ∈ reads := by
  decide

theorem bti_reads : ∀ l ∈ BtiStep.btiReads, l ∈ reads := by
  decide

private theorem tail_reads (target : BitVec 64) : (tail target).Reads reads := by
  apply Prog.Reads.setRegs
  · intro s t r r' _ _ l hm
    simp only [List.mem_singleton] at hm
    subst l
    rfl
  · exact branchProg_reads
      (fun l hm => List.mem_append_left _ (List.mem_append_right _ hm)) target _ _

theorem targetCheck_reads (target : BitVec 64) (kind : GCSInstruction) :
    (targetCheck target kind).Reads reads := by
  apply Prog.Reads.skip (fun _ _ => gcsSitesAgree gcsGateReads_mem)
  apply testRegs_reads (fun _ _ => gcsRunAgree gcsGateReads_mem)
  · exact .call (fun _ _ _ => rfl) (fun addr => advanceEl0Gcs_reads (by decide) (tail_reads addr))
  · exact tail_reads target

theorem program_reads (rn : BitVec 5) : (program rn).Reads reads := by
  apply Prog.Reads.bump
  apply Prog.Reads.peek
  · intro r t h
    unfold Compare.gprValue
    split
    · rename_i hn
      exact agree_gpr h ⟨rn.toNat, hn⟩ (List.mem_append_right _ (List.mem_map_of_mem (by simp)))
    · rfl
  · intro target
    exact targetCheck_reads target _

theorem cfgAfterLoad (target : BitVec 64) (kind : GCSInstruction) (s t : State) (addr : BitVec 64)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (run : LoadCheckGCSRecord target kind s = .ok addr t) :
    ReadyBtiStep.ExecutionConfig t.regs := by
  have frame := loadGcsConfigFrame target kind s addr t run
  simp only [callConfig, Prod.mk.injEq] at frame
  obtain ⟨hel, ha64, hf, hSve, hSme⟩ := frame
  have fc := featureAt_congr hf
  refine ⟨hel.trans cfg.el0, ha64.trans cfg.aarch64, (fc _).trans cfg.aa64el0, ?_, ?_⟩
  · simpa only [noAArch32Above, fc] using cfg.noAArch32Above
  · simpa only [ImplementationParametersWellFormed, maximumNonStreamingVectorLength, fc, hSve, hSme]
      using cfg.implementationParameters

open IsaWitness.Std.Forms.Branch.Return (tailModel)

theorem tail_run (target : BitVec 64) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    tailModel target s = (tail target).run s := by
  let t := {s with regs := Register.BTypeNext.set 0#2 s.regs}
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs :=
    ⟨cfg.el0, cfg.aarch64, cfg.aa64el0, cfg.noAArch32Above, cfg.implementationParameters⟩
  change BranchTo target .BranchType_RET false t = (branchProg target .BranchType_RET false).run t
  exact (branchProg_run target .BranchType_RET false t cfgT).symm

private def checkModel (target : BitVec 64) (kind : GCSInstruction) : SailM Unit := do
  let enabled ← gcsPushGuard
  let checked ← if enabled then
      do
        let addr ← LoadCheckGCSRecord target kind
        advanceGcsPointer
        pure addr
    else pure target
  tailModel checked

-- CORE: a successfully loaded return address is used after the separate GCSPR increment.
private theorem check_run (target : BitVec 64) (kind : GCSInstruction) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    checkModel target kind s = (targetCheck target kind).run s := by
  let t := BtiStep.bumpsState (gcsPushSites s.regs) s
  have ht : t.regs = s.regs := BtiStep.bumpsState_regs _ _
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := ht ▸ cfg
  have hg : gcsPushGuard s = .ok (gcsPushAt s.regs) t := gcsPushPlan s cfg
  simp only [checkModel, targetCheck, Prog.run_skip, testRegs, Prog.run_test, skipState,
    bind, EStateM.bind, hg]
  change _ = if gcsPushAt t.regs = true then
    (Prog.call (fun _ => .mem (.gcsPop target kind))
      (fun addr => advanceEl0Gcs (tail addr))).run t else (tail target).run t
  rw [ht]
  cases he : gcsPushAt s.regs
  · exact tail_run target t cfgT
  · simp only [↓reduceIte, Prog.run_call, gcsPop_run, EStateM.bind]
    cases run : LoadCheckGCSRecord target kind t with
    | error => rfl
    | ok addr u =>
      have cfgU := cfgAfterLoad target kind t u addr cfgT run
      have hPtr := advanceGcsPointer_run u cfgU.el0
      let v := { (bumpState 1759 u) with regs := advanceEl0GcsRegs u.regs }
      have cfgV : ReadyBtiStep.ExecutionConfig v.regs :=
        ⟨cfgU.el0, cfgU.aarch64, cfgU.aa64el0, cfgU.noAArch32Above, cfgU.implementationParameters⟩
      simp only [hPtr, pure, EStateM.pure, advanceEl0Gcs, Prog.run_bump, Prog.run_setRegs, bump_regs]
      exact tail_run addr v cfgV

private theorem xRead64_run (n : Nat) (s : State) (hn : n < 32) :
    X_read (n : Int) 64 s = .ok (Compare.gprValue n s.regs) s := by
  have h := Compare.operand_run 1#1 n s hn
  cases eq : X_read (n : Int) 64 s <;>
    simp (config := {decide := true}) [Compare.operand, Compare.size, eq, Functor.map,
      EStateM.map, Sail.BitVec.castWidth_eq] at h ⊢
  exact h

open IsaWitness.Std.Forms.Branch.Return (rawCheckedTarget)

private theorem guardedReturn_eq (target : BitVec 64) (kind : GCSInstruction) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    guardedReturn target kind s = checkModel target kind s := by
  have hGate := gcsPushPlan s cfg
  let t := BtiStep.bumpsState (gcsPushSites s.regs) s
  simp only [guardedReturn, checkModel, EStateM.bind, bind, hGate]
  cases hg : gcsPushAt s.regs
  · rfl
  · simp only [rawCheckedTarget, ↓reduceIte, EStateM.bind]
    cases hp : LoadCheckGCSRecord target kind t with
    | error => rfl
    | ok a u =>
      simp only [EStateM.bind, advanceGcsPointer, bind]
      cases hGet : GetCurrentGCSPointer () u with
      | error => rfl
      | ok ptr v =>
        cases hSet : SetCurrentGCSPointer (BitVec.addInt ptr 8) v <;>
          simp only [hSet, EStateM.pure, pure, tailModel] <;> rfl

theorem guardedReturn_run (target : BitVec 64) (kind : GCSInstruction) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    guardedReturn target kind s = (targetCheck target kind).run s :=
  (guardedReturn_eq target kind s cfg).trans (check_run target kind s cfg)

theorem execute_run (rn : BitVec 5) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    execute_aarch64_instrs_branch_unconditional_register .BranchType_RET 0 rn.toNat false false true s =
      (program rn).run s := by
  let t := bumpState 4004 s
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := cfg
  have rd : X_read (rn.toNat : Int) 64 (bumpState 4004 s) =
      .ok (Compare.gprValue rn.toNat s.regs) (bumpState 4004 s) :=
    xRead64_run rn.toNat t rn.isLt
  have hstart : execute_aarch64_instrs_branch_unconditional_register .BranchType_RET 0 rn.toNat false false true s =
      guardedReturn (Compare.gprValue rn.toNat s.regs) .GCSInstType_PRET t := by
    simp (config := {decide := true}) only [execute_aarch64_instrs_branch_unconditional_register,
      undefined_GCSInstruction, internal_pick_at, PreSail.internal_pick_at, occLabel_run,
      bind, EStateM.bind, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, ↓reduceIte, rd, guardedReturn, rawCheckedTarget, gcsPushGuard]
    rfl
  rw [hstart, guardedReturn_run _ _ t cfgT]
  rfl

end IsaWitness.Std.Forms.Branch.Return
