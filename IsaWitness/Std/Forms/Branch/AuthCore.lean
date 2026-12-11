/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.Branch.AuthFrame
public import IsaWitness.Std.Forms.Branch.IndirectCall
public import IsaWitness.Std.Forms.Branch.ReturnCore
public import IsaWitness.Std.Kit.UserView.Liftable

@[expose] public section

/-! Exact authenticated branch execution, abstract over the typed authentication call. -/
open ArmFull ArmFull.Functions Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std.SimdAccess IsaWitness.Std.Regime IsaWitness.Std.Memory

namespace IsaWitness.Std.Forms.Branch.PAuth

set_option autoImplicit false

def modifier (fromSp : Bool) (rm : BitVec 5) (r : Regs) : BitVec 64 :=
  if fromSp then Register.SP_EL0.get r else Indirect.target rm r

private def modifierModel (fromSp : Bool) (rm : BitVec 5) : SailM (BitVec 64) :=
  if fromSp then SP_read () else X_read rm.toNat 64

private theorem spRead_run (s : State) (hel : s.regs.PSTATE.EL = EL0) :
    SP_read () s = .ok (Register.SP_EL0.get s.regs) s := by
  simp only [SP_read, bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE_get]
  split <;> simp only [EStateM.bind, PreSail.readReg_apply, Register.PSTATE_get, hel, BEq.rfl, ↓reduceIte]

private theorem modifier_run (fromSp : Bool) (rm : BitVec 5) (s : State) (hel : s.regs.PSTATE.EL = EL0) :
    modifierModel fromSp rm s = .ok (modifier fromSp rm s.regs) s := by
  cases fromSp
  · exact Indirect.target_run rm s
  · exact spRead_run s hel

def authModel (keyA : Bool) (ptr modifier : BitVec 64) : SailM (BitVec 64) :=
  if keyA then AuthIA ptr modifier true else AuthIB ptr modifier true

private theorem authConfig (keyA : Bool) (ptr modifier : BitVec 64) (s t : State) (addr : BitVec 64)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (run : authModel keyA ptr modifier s = .ok addr t) :
    ReadyBtiStep.ExecutionConfig t.regs := by
  have frame : callConfig t = callConfig s := by
    cases keyA
    · simp only [authModel, Bool.false_eq_true, ↓reduceIte] at run
      exact authIB_success_frame ptr modifier true s addr t run
    · simp only [authModel, ↓reduceIte] at run
      exact authIA_success_frame ptr modifier true s addr t run
  simp only [callConfig, Prod.mk.injEq] at frame
  obtain ⟨hel, ha64, hf, hSve, hSme⟩ := frame
  have fc := featureAt_congr hf
  refine ⟨hel.trans cfg.el0, ha64.trans cfg.aarch64, (fc _).trans cfg.aa64el0, ?_, ?_⟩
  · simpa only [noAArch32Above, fc] using cfg.noAArch32Above
  · simpa only [ImplementationParametersWellFormed, maximumNonStreamingVectorLength, fc, hSve, hSme]
      using cfg.implementationParameters

def authenticate (op : Bool → BitVec 64 → BitVec 64 → Call (BitVec 64))
    (rn rm : BitVec 5) (fromSp keyA : Bool) (next : BitVec 64 → Prog) : Prog :=
  .bump 4004 <| .peek (Indirect.target rn) fun ptr =>
    .peek (modifier fromSp rm) fun mod =>
      .call (fun _ => op keyA ptr mod) next

private theorem authenticate_reads {ls : List Loc}
    (gr : ∀ l ∈ Indirect.reads, l ∈ ls) (sp : Loc.field .SP_EL0 ∈ ls)
    (op : Bool → BitVec 64 → BitVec 64 → Call (BitVec 64))
    (rn rm : BitVec 5) (fromSp keyA : Bool) (next : BitVec 64 → Prog)
    (nextReads : ∀ addr, (next addr).Reads ls) :
    (authenticate op rn rm fromSp keyA next).Reads ls := by
  apply Prog.Reads.bump
  refine .peek (fun r t h => Indirect.target_reads rn r t (fun l hl => h l (gr l hl))) ?_
  intro ptr
  apply Prog.Reads.peek
  · intro r t h
    cases fromSp
    · exact Indirect.target_reads rm r t (fun l hl => h l (gr l hl))
    · exact agree_SP_EL0 h sp
  · intro mod
    exact .call (fun _ _ _ => rfl) nextReads

private theorem authenticate_run
    (op : Bool → BitVec 64 → BitVec 64 → Call (BitVec 64))
    (hop : ∀ key ptr mod s, (op key ptr mod).run s = authModel key ptr mod s)
    (rn rm : BitVec 5) (fromSp keyA : Bool) (next : BitVec 64 → Prog) (continuation : BitVec 64 → SailM Unit)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (hnext : ∀ addr t, ReadyBtiStep.ExecutionConfig t.regs → continuation addr t = (next addr).run t) :
    (authenticate op rn rm fromSp keyA next).run s =
      EStateM.bind (authModel keyA (Indirect.target rn s.regs) (modifier fromSp rm s.regs))
        continuation (bumpState 4004 s) := by
  let t := bumpState 4004 s
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := cfg
  simp only [authenticate, Prog.run_bump, Prog.run_peek, Prog.run_call, hop, bump_regs, EStateM.bind]
  cases h : authModel keyA (Indirect.target rn s.regs) (modifier fromSp rm s.regs) t with
  | error => rfl
  | ok addr u =>
    exact (hnext addr u (authConfig keyA _ _ t u addr cfgT h)).symm

inductive Kind
  | jump | call | ret

def Kind.branchType : Kind → BranchType
  | .jump => .BranchType_INDIR
  | .call => .BranchType_INDCALL
  | .ret => .BranchType_RET

def recordKind (keyA : Bool) : GCSInstruction :=
  if keyA then .GCSInstType_PRETAA else .GCSInstType_PRETAB

def next (kind : Kind) (rn : BitVec 5) (keyA : Bool) (addr : BitVec 64) : Prog :=
  match kind with
  | .jump => Indirect.takeTarget rn addr
  | .call => Indirect.pushThenLink addr
  | .ret => Return.targetCheck addr (recordKind keyA)

private def modelNext (kind : Kind) (rn : BitVec 5) (keyA : Bool) (addr : BitVec 64) : SailM Unit :=
  match kind with
  | .jump => fun s => (do
      writeReg Register.BTypeNext (Indirect.jumpType rn s.regs)
      BranchTo addr .BranchType_INDIR false : SailM Unit) s
  | .call => Indirect.guardedLink addr
  | .ret => Return.guardedReturn addr (recordKind keyA)

private theorem next_run (kind : Kind) (rn : BitVec 5) (keyA : Bool) (addr : BitVec 64)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    modelNext kind rn keyA addr s = (next kind rn keyA addr).run s := by
  cases kind
  · exact (Indirect.takeTarget_jump rn addr s cfg).symm
  · exact Indirect.guardedLink_run addr s cfg
  · exact Return.guardedReturn_run addr (recordKind keyA) s cfg

def reads : List Loc :=
  .field .SP_EL0 :: (Indirect.callReads ++ Return.reads)

theorem bti_reads : ∀ l ∈ BtiStep.btiReads, l ∈ reads :=
  fun l h => List.mem_cons_of_mem _ (List.mem_append_left _ (Indirect.callBtiReads l h))

private theorem next_reads (kind : Kind) (rn : BitVec 5) (keyA : Bool) (addr : BitVec 64) :
    (next kind rn keyA addr).Reads reads := by
  have hCall : ∀ l ∈ Indirect.callReads, l ∈ reads :=
    fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ h)
  have hRet : ∀ l ∈ Return.reads, l ∈ reads :=
    fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
  cases kind
  · exact UserView.Prog.Reads.mono (fun l h => hCall l (List.mem_append_left _ h))
      (Indirect.takeTarget_reads rn addr)
  · exact UserView.Prog.Reads.mono hCall (Indirect.pushThenLink_reads addr)
  · exact UserView.Prog.Reads.mono hRet (Return.targetCheck_reads addr (recordKind keyA))

def program (op : Bool → BitVec 64 → BitVec 64 → Call (BitVec 64))
    (kind : Kind) (rn rm : BitVec 5) (fromSp keyA : Bool) : Prog :=
  authenticate op rn rm fromSp keyA (next kind rn keyA)

theorem program_reads (op : Bool → BitVec 64 → BitVec 64 → Call (BitVec 64))
    (kind : Kind) (rn rm : BitVec 5) (fromSp keyA : Bool) :
    (program op kind rn rm fromSp keyA).Reads reads :=
  authenticate_reads
    (fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ h)))
    (List.Mem.head _) op rn rm fromSp keyA _ (next_reads kind rn keyA)

private theorem program_run (op : Bool → BitVec 64 → BitVec 64 → Call (BitVec 64))
    (hop : ∀ key ptr mod s, (op key ptr mod).run s = authModel key ptr mod s)
    (kind : Kind) (rn rm : BitVec 5) (fromSp keyA : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    (program op kind rn rm fromSp keyA).run s =
      EStateM.bind (authModel keyA (Indirect.target rn s.regs) (modifier fromSp rm s.regs))
        (modelNext kind rn keyA) (bumpState 4004 s) :=
  authenticate_run op hop rn rm fromSp keyA _ _ s cfg (fun addr t c => next_run kind rn keyA addr t c)

-- CORE: match the frozen source continuation after the successful typed auth call.
set_option maxHeartbeats 150000 in
theorem execute_run (op : Bool → BitVec 64 → BitVec 64 → Call (BitVec 64))
    (hop : ∀ key ptr mod s, (op key ptr mod).run s = authModel key ptr mod s)
    (kind : Kind) (rn rm : BitVec 5) (fromSp keyA : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    execute_aarch64_instrs_branch_unconditional_register kind.branchType rm.toNat rn.toNat true fromSp keyA s =
      (program op kind rn rm fromSp keyA).run s := by
  have rd : X_read rn.toNat 64 (bumpState 4004 s) =
      .ok (Indirect.target rn s.regs) (bumpState 4004 s) :=
    Indirect.target_run rn (bumpState 4004 s)
  have md : (if fromSp then SP_read () else X_read rm.toNat 64 : SailM (BitVec 64)) (bumpState 4004 s) =
      .ok (modifier fromSp rm s.regs) (bumpState 4004 s) :=
    modifier_run fromSp rm (bumpState 4004 s) cfg.el0
  have authEq : (if keyA then AuthIA (Indirect.target rn s.regs) (modifier fromSp rm s.regs) true
      else AuthIB (Indirect.target rn s.regs) (modifier fromSp rm s.regs) true : SailM (BitVec 64))
      (bumpState 4004 s) =
      authModel keyA (Indirect.target rn s.regs) (modifier fromSp rm s.regs) (bumpState 4004 s) := rfl
  rw [program_run op hop kind rn rm fromSp keyA s cfg]
  cases kind <;>
    simp (config := {decide := true}) only [execute_aarch64_instrs_branch_unconditional_register,
      Kind.branchType, undefined_GCSInstruction, internal_pick_at, PreSail.internal_pick_at,
      occLabel_run, PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get, bind, EStateM.bind, pure, EStateM.pure,
      ↓reduceIte, rd, md, authEq, modelNext]
  all_goals
    cases hAuth : authModel keyA (Indirect.target rn s.regs) (modifier fromSp rm s.regs)
      (bumpState 4004 s) <;> try rfl
  case jump.ok addr u =>
    simp only [PreSail.readReg_apply, Register.InGuardedPage, Regs.ref_Bool, Indirect.jumpType]
    cases u.regs.bank_Bool .InGuardedPage <;>
      cases (rn.toNat == 16 || rn.toNat == 17) <;> rfl
  case call.ok addr u =>
    exact Indirect.callModel_eq addr u


/-- Replay the frozen instruction-address authentication call with the selected key. -/
def authCall (keyA : Bool) (ptr mod : BitVec 64) : Call (BitVec 64) :=
  .pac (.auth (if keyA then .ia else .ib) ptr mod true)

theorem authCall_run (keyA : Bool) (ptr mod : BitVec 64) (s : State) :
    (authCall keyA ptr mod).run s = authModel keyA ptr mod s := by
  cases keyA <;>
    simp only [authCall, authModel, Bool.false_eq_true, ite_false, ite_true, Call.run, PacOp.run]


end IsaWitness.Std.Forms.Branch.PAuth
