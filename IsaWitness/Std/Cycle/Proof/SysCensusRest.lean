/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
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
open IsaWitness.Std.Forms.System

private def RegOnly : ∀ {α : Type}, State → Call α → Prop
  | _, _, .userSys (.read _ _) | _, _, .userSys (.write _ _) => True
  | _, _, .userSys _ => False
  | _, _, _ => True

private theorem regOnly_of_kinds {f : Form} (w : FormWitness f)
    (out : CallKind.userSys ∉ w.effects.calls ∧ CallKind.timedWait ∉ w.effects.calls) :
    ∀ cs ∈ w.spec.cases, ∀ (R : Type) [SailReal R] x,
      (cs.prog R x).CallArgs @RegOnly (fun _ => True) := by
  intro cs hc R _ x
  apply callArgs_of_calls _ (w.effects.calls_ok cs hc R x)
  intro α u a ha
  cases a with
  | userSys op => cases op <;> first | exact trivial | exact (out.1 ha).elim | exact (out.2 ha).elim
  | _ => trivial

private theorem registersOnly {f : Form} {w : FormWitness f} (mem : f ∈ systemSys)
    (canon : fullInventory f = some w) :
    ∀ cs ∈ w.spec.cases, ∀ (R : Type) [SailReal R] x,
      (cs.prog R x).CallArgs @RegOnly (fun _ => True) := by
  simp only [systemSys, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · change some Mrs.keyedWitness = some w at canon
    obtain rfl := Option.some.inj canon
    ca_cases
    all_goals simp [RegOnly]
  · change some Msr.keyedWitness = some w at canon
    obtain rfl := Option.some.inj canon
    ca_cases
    all_goals simp [RegOnly]
  · change some MsrImmediate.fullWitness = some w at canon
    obtain rfl := Option.some.inj canon
    exact regOnly_of_kinds _ (by decide +kernel)
  · change some Sys.fullWitness = some w at canon
    obtain rfl := Option.some.inj canon
    exact regOnly_of_kinds _ (by decide +kernel)
  · change some Sysl.fullWitness = some w at canon
    obtain rfl := Option.some.inj canon
    exact regOnly_of_kinds _ (by decide +kernel)
  · change some Sysp.fullWitness = some w at canon
    obtain rfl := Option.some.inj canon
    exact regOnly_of_kinds _ (by decide +kernel)

private theorem registerCall {W : Footprint} {x : State} {α : Type} (a : Call α) (u : State)
    (hk : a.kind = .userSys) (hi : ExecInvP W x u) (hq : ErrorCallQ u a) (reg : RegOnly u a) :
    (¬ PartTakenTerm a → RunOK2 (ExecInvP W x) (fun v => projRegs v = projRegs x) (TakenRegs x) (a.run u)) ∧
    (PartTakenTerm a → RunOK2 (fun _ => True) (fun v => projRegs v = projRegs x) (TakenRegs x) (a.run u)) := by
  cases a with
  | userSys op =>
    cases op with
    | read k t => exact ⟨fun h => (h trivial).elim, fun _ => userSysRead_errorOK k t hi⟩
    | write k t => exact ⟨fun h => (h trivial).elim,
        fun _ => userSysWrite_errorOK_of_writable k t hq.scope hi⟩
    | _ => exact False.elim reg
  | mem op => cases op <;> contradiction
  | exc e => cases e <;> contradiction
  | sys op => cases op <;> contradiction
  | _ => contradiction

/-- The six system forms use only register reads and writes at userSys sites.
No ESB or DC ZVA assumption is needed for userSys. General SYS dispatch
(including its own DC ZVA route) remains in the two system call kinds. -/
theorem systemSys_exit (H : S3Hyp inv s c acc)
    {sF sX r : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (reach : ReachExec s sF sX drawn w) (form : ExecForm real inv w sX r d cs)
    (args : (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True))
    (mem : d.form ∈ systemSys)
    (sys : ErrorCalls (censusWritesFp d.witness) [.sys, .sysInstr128] sX @PartTakenTerm) :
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
  have init := (formGapCtx H reach form).2
  have args' := Prog.CallArgs.and scope (registersOnly mem canon cs form.1 real d.fields)
  have callsOK {α : Type} (a : Call α) (v : State) (hk : a.kind ∈ d.witness.effects.calls)
      (hi : ExecInvP W sX v) (ha : ErrorCallQ v a ∧ RegOnly v a) :
      (¬ PartTakenTerm a → RunOK2 (ExecInvP W sX) (fun z => projRegs z = projRegs sX) (TakenRegs sX) (a.run v)) ∧
      (PartTakenTerm a → RunOK2 (fun _ => True) (fun z => projRegs z = projRegs sX) (TakenRegs sX) (a.run v)) := by
    have k := kinds _ hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at k
    rcases k with b | s | r | p | t
    · exact btiErrorCalls W sX @PartTakenTerm a v (by rw [b]; decide) hi ha.1
    · exact sys a v (by rw [s]; decide) hi ha.1
    · exact registerCall a v r hi ha.1 ha.2
    · exact sys a v (by rw [p]; decide) hi ha.1
    · exact accessErrorCalls W sX @PartTakenTerm a v (by rw [t]; decide) hi ha.1
  have eq := projRegs_of_execInvP init
  have result := prog_errorQuiet_sets (Is := ExecInvP W sX) (Iw := fun v => projRegs v = projRegs sX)
    (E := TakenRegs sX) (R := Exception.Iesb.entryReadLocs ++ userLocs) (P := CensusSet W)
    (Term := @PartTakenTerm) (Q := fun {_} v a => ErrorCallQ v a ∧ RegOnly v a)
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
