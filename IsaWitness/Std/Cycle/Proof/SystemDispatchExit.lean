/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.SystemDispatchScope
public import IsaWitness.Std.Cycle.Proof.SystemDispatchDefs
import all IsaWitness.Std.Cycle.Proof.S3LandScopeSys
import all IsaWitness.Std.Forms.System.Immediate
import all IsaWitness.Std.Forms.System.Sysl
import all IsaWitness.Std.Forms.System.Sysp.Defs
import all IsaWitness.Std.Cycle.Proof.S3UserSysCallsT
public import IsaWitness.Std.Cycle.Proof.TimedWaitExit
public import IsaWitness.Std.Cycle.Proof.SupervisorObserved
public import IsaWitness.Std.Cycle.Proof.SystemSysOrder
public import IsaWitness.Std.Cycle.Proof.UserSysKeyedErr
import all IsaWitness.Std.Cycle.Proof.S3EsbInventoryBase
import all IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
import all IsaWitness.Std.Forms.System.KeyedWitness
import all IsaWitness.Std.Forms.System.Registers
import all IsaWitness.Std.Forms.System.ImmediateComplete
import all IsaWitness.Std.Forms.System.Sysp
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.ErrorCensus
import all IsaWitness.Std.Forms.Table
public import IsaWitness.Std.Cycle.Proof.FaultCases
public import IsaWitness.Std.Cycle.Proof.StaticFaultForm
public import IsaWitness.Std.Cycle.Proof.CheckedVectorLogic
public import IsaWitness.Std.Cycle.Proof.DirectErrorCall
public import IsaWitness.Std.Cycle.Proof.SimpleErrorForm
import all IsaWitness.Std.Base.Schema.Defs
public import IsaWitness.Std.Cycle.Proof.ErrorQuietSets
public import IsaWitness.Std.Cycle.Proof.FormErrorProjection
public import IsaWitness.Std.Cycle.Proof.S3CensusInventoryV2
public import IsaWitness.Std.Cycle.Proof.S3CensusSlowV2Proved
import all IsaWitness.Std.Cycle.Proof.S3PartTakenScoped
import all IsaWitness.Std.Cycle.Proof.S3FormInst
import all IsaWitness.Std.Cycle.Proof.S3ProjQuietRun
import all IsaWitness.Std.Cycle.Proof.S3CensusFp
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Defs.ProgRun
public import IsaWitness.Std.Cycle.Proof.RaiseProjection
public import IsaWitness.Std.Cycle.Proof.OtherCycleRegs
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3SeeRetryFinal
import all IsaWitness.Std.Cycle.Proof.S3DrawsInventoryFree
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Cycle.Proof.EntryExecCases
public import IsaWitness.Std.Cycle.Proof.RetryTailProjection
public import IsaWitness.Std.Release.Premises.SvcHost
import all IsaWitness.Std.Cycle.Stmt.S3ScopedV1
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.Proof.S3ScopedV2
import all IsaWitness.Std.Cycle.Proof.S3PartTakenScopedCfgDefs
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.Release
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}

open IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
open IsaWitness.Std.Forms.System IsaWitness.Std.Cycle.Proof.S3LandScope

private theorem callScoped {W : Footprint} {x : State} {α : Type} (a : Call α) (u : State)
    (dispatch : SystemDispatchErrors W x) (ctx : GapCtx W x)
    (fp : WriteFpOK W) (hd : W.Pairwise Exception.Disj) (cfg : CfgScope u)
    (hk : a.kind = .userSys ∨ a.kind = .sys ∨ a.kind = .sysInstr128) (hi : ExecInvP W x u) (hq : ErrorCallQ u a) (reg : SystemDispatchScope u a) (enc : SysEncQ u a) :
    (¬ PartTakenTerm a → RunOK2 (ExecInvP W x) (fun v => projRegs v = projRegs x) (TakenRegs x) (a.run u)) ∧
    (PartTakenTerm a → RunOK2 (fun _ => True) (fun v => projRegs v = projRegs x) (TakenRegs x) (a.run u)) := by
  cases a with
  | userSys op =>
    cases op with
    | read k t => exact ⟨fun h => (h trivial).elim, fun _ => userSysRead_errorOK k t hi⟩
    | write k t => exact ⟨fun h => (h trivial).elim,
        fun _ => userSysWrite_errorOK_of_writable k t hq.scope hi⟩
    | _ => exact False.elim reg
  | sys op =>
    cases op with
    | accessCheck a b c d e f g =>
      refine ⟨fun _ => ?_, fun ht => False.elim ht⟩
      change RunOK2 _ _ _ (AArch64_CheckSystemAccess a b c d e f g u)
      rw [checkSystemAccess_run hi.1]
      exact (runOK2_ok _ _).2 hi
    | writePState field operand =>
      exact ⟨fun hn => (hn trivial).elim, fun _ => writePState_errorOK field operand hi hq⟩
    | read128 | write128 => exact False.elim reg
    | _ => exact dispatch _ u trivial ctx fp hd cfg hi hq enc
  | mem op => cases op <;> simp [Call.kind, Mem.Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

theorem systemDispatch_exit (H : S3Hyp inv s c acc)
    {sF sX r : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (reach : ReachExec s sF sX drawn w) (form : ExecForm real inv w sX r d cs)
    (args : (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True))
    (mem : d.form ∈ systemSys)
    (cfg : CfgScope s) (sys : SystemDispatchErrors (censusWritesFp d.witness) sX) :
    ExactFormExit (cs.prog real d.fields) sX r := by
  intro u
  have canon := H.invCanon _ _ d.inInv
  have cen := S3PartTakenCensusV2.inventory_census2_v2 S3CensusSlowV2.censusSlowV2_proved _ _ canon
  have safe := S3PartTakenCensusV2.drawsSafe_fullInventory_free _ _ canon real cs form.1 d.fields
  have sets := cen.1.1 real cs form.1 d.fields
  have allowed := cen.2.2.1 real cs form.1 d.fields
  have structural := cen.2.2.2.1 real cs form.1 d.fields
  have scope : (cs.prog real d.fields).CallArgs @ErrorCallQ (fun _ => True) :=
    Prog.CallArgs.and args structural
  let W := censusWritesFp d.witness
  have hd : W.Pairwise Exception.Disj := cen.1.2.2.2.1
  obtain ⟨kinds, h⟩ := systemSys_order mem canon
  have order := h cs form.1 real d.fields
  have hq := order.1.quiet safe
  obtain ⟨ctx, init⟩ := formGapCtx H reach form
  have hfix := (reachExec_execInv H reach).2.2.2
  have cfgX := cfgScope_sX H.toS3HypBase reach (fun _ => by simp only [featureAt, hfix]) cfg
  have allowedOps := systemDispatchScope_of_inventory mem canon cs form.1 real d.fields
  have bounds := encProgs_inventory _ _ canon cs form.1 real d.fields
  have args' := Prog.CallArgs.and scope (Prog.CallArgs.and allowedOps bounds)
  have callsOK {α : Type} (a : Call α) (v : State) (hk : a.kind ∈ d.witness.effects.calls)
      (hi : ExecInvP W sX v) (ha : ErrorCallQ v a ∧ (SystemDispatchScope v a ∧ SysEncQ v a)) :
      (¬ PartTakenTerm a → RunOK2 (ExecInvP W sX) (fun z => projRegs z = projRegs sX) (TakenRegs sX) (a.run v)) ∧
      (PartTakenTerm a → RunOK2 (fun _ => True) (fun z => projRegs z = projRegs sX) (TakenRegs sX) (a.run v)) := by
    have k := kinds _ hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at k
    rcases k with b | s | r | p | t
    · exact btiErrorCalls W sX @PartTakenTerm a v (by rw [b]; decide) hi ha.1
    · exact callScoped a v sys ctx (censusWriteFp d H.toS3HypBase).1 hd
        (cfgScope_of_gap ctx hi.1 cfgX) (.inr (.inl s)) hi ha.1 ha.2.1 ha.2.2
    · exact callScoped a v sys ctx (censusWriteFp d H.toS3HypBase).1 hd
        (cfgScope_of_gap ctx hi.1 cfgX) (.inl r) hi ha.1 ha.2.1 ha.2.2
    · exact callScoped a v sys ctx (censusWriteFp d H.toS3HypBase).1 hd
        (cfgScope_of_gap ctx hi.1 cfgX) (.inr (.inr p)) hi ha.1 ha.2.1 ha.2.2
    · exact accessErrorCalls W sX @PartTakenTerm a v (by rw [t]; decide) hi ha.1
  have eq := projRegs_of_execInvP init
  have result := prog_errorQuiet_sets (Is := ExecInvP W sX) (Iw := fun v => projRegs v = projRegs sX)
    (E := TakenRegs sX) (R := Exception.Iesb.entryReadLocs ++ userLocs) (P := CensusSet W)
    (Term := @PartTakenTerm) (Q := fun {_} v a => ErrorCallQ v a ∧ (SystemDispatchScope v a ∧ SysEncQ v a))
    (fun g fp hfp dis fr s hs =>
      ⟨execInvW_set_census W hd g fp hfp (fun l hl => dis l (List.mem_append_left _ hl)) fr s hs.1,
       fun k hk => UserView.LocAlg.agreeAt_trans (hs.2 k hk)
        (agree_of_disjointP (fr s) (fun l hl => dis l (List.mem_append_right _ hl)) s.regs k hk)⟩)
    (fun _ _ hr hm ht h => ⟨execInvW_same hr hm ht h.1, by rw [hr]; exact h.2⟩)
    (fun a v hk hi ha => (callsOK a v hk hi ha).1)
    (fun a v hk hi ha => (callsOK a v hk hi ha).2)
    (fun e v hk hi => by
      have ready := hi.1.1.1.1
      have ha := raiseOK_allowed e v hk ready
      refine ⟨ha.1, ?_⟩
      split
      · exact fun _ => ⟨UserView.exec_to_end ready, projRegs_of_execInvP hi⟩
      · exact projRegs_of_execInvP hi)
    _ hq sets (d.witness.effects.calls_ok cs form.1 real d.fields) allowed safe _ args' r init trivial
  constructor
  · intro e he hk _
    have no : IsExceptionTaken e = false := by
      cases e <;> simp [IsUNDEFINED, IsUNPREDICTABLE, IsExceptionTaken] at hk ⊢
    rw [he] at result
    simpa only [eq, no, Bool.false_eq_true, ite_false] using result.2
  · intro he
    rw [he] at result
    simpa only [eq, TakenRegs, IsExceptionTaken, ite_true] using result.2


end
end IsaWitness.Std.Cycle.Proof
