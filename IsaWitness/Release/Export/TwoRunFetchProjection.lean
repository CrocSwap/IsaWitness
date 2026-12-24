/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.Facts
import IsaWitness.ModelIface.Step.Export.C2
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.S3El3TrapHandoffs
public import IsaWitness.Release.Export.TwoRunFaultProjection
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.S3Fetch
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Fetch
public import IsaWitness.ModelIface.Step.Export.UserFaultConfig
public import IsaWitness.ModelIface.Step.Export.UserEndFrame
public import IsaWitness.ModelIface.Step.Export.UserSyncEnd
public import IsaWitness.ModelIface.Step.Export.S3ExecChain
public import IsaWitness.ModelIface.Step.Export.S3Prefix
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Core.Export.InstrFrameFacts
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Arch.Export.ReceiptTransport
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Step.Export.S3SyncEnd

@[expose] public noncomputable section
namespace IsaWitness.Release.Export.FaultProjection
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.SveV1
open IsaWitness.ModelIface IsaWitness.ModelIface.Model
open IsaWitness.Cycle.Proof.User
open IsaWitness.Release.Export.TwoRunMachineTop
open IsaWitness.ModelIface.Step.Export.ScalarLdpSupply
open IsaWitness.Std.ArchFacts
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 40000
attribute [local instance] IsaWitness.Std.SveV1.stepSupplier

/-- The synchronous epilogue keeps the saved view in the exception banks. -/
private theorem afterEnd {s u t : State} (h : SavedOrClear s u) (done : SyncEnd u t)
    (post : Arch.S3Fetch.FetchEntryPost s u) :
    SavedOrClear s t ∧ (∀ v, cfgAt t v = cfgAt u v) ∧ t.mem = u.mem := by
  obtain ⟨nz, regs, rest⟩ := h
  have el := done.2.1.elPreserved
  obtain ⟨proj, bank⟩ := Step.UserSyncEnd.Facts.projRegs_of_syncEnd done post.1 post.2.1 nz
  have ps : spsrAt t.regs = spsrAt u.regs := by simp only [spsrAt, el, bank]
  refine ⟨⟨el ▸ nz, proj.trans regs, by rw [ps]; exact rest⟩, ?_, done.2.1.memPreserved⟩
  have sep : translationControlLocs.all (fun l =>
      Step.UserEndFrame.userEndFp.all (fun w => !w.overlaps l)) = true := by decide +kernel
  intro v
  apply IsaWitness.Export.C2.cfgAtControlLocal u t v
  intro l hl
  have away := List.all_eq_true.mp sep l hl
  exact Step.UserEndFrame.Facts.userEnd_agree u t post.1 post.2.1 done.1 l
    (fun w hw => by simpa using List.all_eq_true.mp away w hw) l (List.Mem.head _)


private theorem cfgAt_fetchFrame {s u : State}
    (frame : fetchEntryFp.restore s.regs u.regs = s.regs) (v : BitVec 64) :
    cfgAt u v = cfgAt s v := by
  have sep : translationControlLocs.all (fun l =>
      fetchEntryFp.all (fun w => !LocAlg.overlap l w)) = true := by decide +kernel
  symm
  apply IsaWitness.Export.C2.cfgAtControlLocal u s v
  intro l hl
  have away : ∀ w ∈ fetchEntryFp, LocAlg.overlap l w = false :=
    fun w hw => by simpa using List.all_eq_true.mp (List.all_eq_true.mp sep l hl) w hw
  have agreeEq := LocAlg.copy_restore_comm away u.regs s.regs u.regs
  rw [frame, LocAlg.copy_self, frame] at agreeEq
  exact agreeEq

private theorem targetEL (a : EntryQ) (el : BitVec 2) (p : ProcState) :
    (entryPState a el p).EL = el := by
  unfold entryPState
  cases a.mte <;> cases a.ssbs <;> cases a.bti <;> cases a.uao <;> cases a.panSet <;>
    cases a.nmi <;> rfl

private theorem faultEntry {s : State} (p : SaveFeatures s) (ready : CycleExecReady s)
    (scope : FetchScopeNS s) {c : Translate.Cfg} (cfg : cfgAt s s.regs._PC = some c)
    (host : c.regime = .Regime_EL20)
    (faults : ∀ a ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∃ k l, a.outcome = .fault k l)
    (noUpd : ∀ a ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∀ k l, a.outcome = .fault k l → a.update = none)
    (sync : CycleSynchronousEntryConfig s.regs) (it : Register.ShouldAdvanceIT.get s.regs = false) :
    ∃ z t, __FetchInstr s.regs._PC s = .error (.User (.Error_ExceptionTaken ())) z ∧
      userEnd z = .ok () t ∧ SavedOrClear s t ∧ (∀ v, cfgAt t v = cfgAt s v) ∧ t.mem = s.mem := by
  have quiet := IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.S3El3TrapHandoffs.catchQuiet_of_off s s ready.1.off ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨z, fetch, outcome, post, u, el, rec, frame, ctx, q, take, lvl, _⟩ :=
    IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.S3Fetch.fetchFault_entry_cut_lvl s ready.1.user
      (Arch.S3Fetch.Facts.haltedAt_of_off ready.1.off) scope.softwareStepOff
      ready.1.off.speIdle quiet scope c cfg faults noUpd sync ready.2 it
  obtain ⟨_,_,_,_,_,_,_,original,_⟩ := outcome
  obtain ⟨_,_,_,_,_,_,_,_,_,mem,_⟩ := original
  have obs := (Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts.takeException_observed (hMF := inferInstance)
    el rec s.regs._PC 0 u ctx q).2 _ z take
  have receipt := obs.2
  have el0 : u.regs.PSTATE.EL = 0#2 :=
    (congrArg (fun r : Regs => r.PSTATE.EL) frame).trans p.el
  have a64 : u.regs.PSTATE.nRW = 0#1 :=
    (congrArg (fun r : Regs => r.PSTATE.nRW) frame).trans scope.aarch64
  have rme : featureAt u.regs .FEAT_RME = false :=
    (congrArg (fun r : Regs => featureAt r .FEAT_RME) frame).trans ready.2.1
  have cfgU : cfgAt u s.regs._PC = some c := (cfgAt_fetchFrame frame _).trans cfg
  obtain ⟨_, facts⟩ := IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.Facts.cfgAt_facts cfgU
  have cfgZ (v : BitVec 64) : cfgAt z v = cfgAt s v :=
    (Leak.AtEL.cfgAt_receipt el0 a64 rme (by rw [← host]; exact facts.regime) lvl receipt v).trans
      (cfgAt_fetchFrame frame v)
  have proj : projRegs u = projRegs s := by
    have eq := congrArg (fun r : Regs => projRegs {s with regs := r}) frame
    exact eq
  have vec := Arch.UserEntryVlow.Facts.low el rec _ _ u ctx q _ _ take
  obtain ⟨a, d, reads, _, ps, state, _, _, kept, _⟩ := id receipt
  have target : z.regs.PSTATE.EL = el := by
    rw [state]; exact targetEL a el u.regs.PSTATE
  have levels : el = 1#2 ∨ el = 2#2 ∨ el = 3#2 := lvl.imp_right Or.inl
  have nz : z.regs.PSTATE.EL ≠ 0#2 := by rw [target]; rcases lvl with rfl | rfl <;> decide
  have pr : projRegs z = projRegs s := by
    have k := entryKept_of_receipt (extra := []) levels (by decide) (by simpa using kept)
    have r := projRegs_of_receipt (sub := Iesb.entrySub)
      (M := fun x y => y.mem = x.mem ∧ y.tags = x.tags)
      (rec := rec) (off := 0) (ret := s.regs._PC) el0 a64 levels target receipt k vec
    rw [r, proj, IsaWitness.Cycle.Proof.User.projRegs_pc_el0 p.el]
  have saved : SavedUserSpsr s.regs (spsrAt z.regs) := by
    have eq : spsrAt z.regs = entrySpsr a rec d := by
      rcases lvl with rfl | rfl <;> simp [spsrAt, target] <;> exact ps
    rw [eq]
    have flags : SavedUserSpsr u.regs (entrySpsr a rec d) := savedUserSpsr_of_reads a64 reads
    change SavedUserSpsr (fetchEntryFp.restore s.regs u.regs) _ at flags
    rwa [frame] at flags
  obtain ⟨_,_,_,_,il,dit,ssbs,bt⟩ := saved
  have atEntry : SavedOrClear s z :=
    ⟨nz, pr, dit p.dit, ssbs p.ssbs, bt p.bti, il⟩
  obtain ⟨t, done, _⟩ := Step.S3SyncEnd.Facts.syncEnd_of_epilogueReady z post.1 post.2.1
    post.2.2.1 (.inr post.2.2.2.1)
  obtain ⟨atEnd, cfgEnd, memEnd⟩ := afterEnd atEntry done post
  exact ⟨z, t, fetch, done.1, atEnd, fun v => (cfgEnd v).trans (cfgZ v), memEnd.trans mem⟩

/-- Determinism fixes all prefix states, without an assumption that the
instruction fetch itself succeeds. -/
private theorem fetchPrefix {s t : State} (ready : StepReady s) (fault : FetchStageFault s t) :
    ∃ (drawn : __InstrEnc × BitVec 32) (m : State) (e : exception) (u : State),
      ReachFetch s m drawn ∧
      (do let fetched ← __FetchInstr s.regs._PC
          userMid fetched.1 fetched.2
          pure fetched : SailM (__InstrEnc × BitVec 32)) m = .error (.User e) u ∧
      ((∃ h, execHandler drawn.1 drawn.2 e u = .ok () h ∧ userEnd h = .ok () t) ∨
       (∃ e' v, (do let _ ← execHandler drawn.1 drawn.2 e; userEnd : SailM Unit) u =
         .error (.User e') v ∧ topHandler e' v = .ok () t)) := by
  obtain ⟨req,s0,s1,draw,poll,cases'⟩ := fault
  obtain ⟨s2,d,s3,m,reset,pre,addr⟩ :=
    Step.S3Prefix.Facts.partPrefix_step s ready req s0 s1 draw poll
  rcases cases' with ⟨e,u,bad,_⟩ | ⟨a,b,c,e,u,reset',pre',bad,rest⟩
  · simp only [bind, EStateM.bind, reset, pre] at bad
    cases bad
  · rw [reset] at reset'; cases reset'
    rw [pre] at pre'; cases pre'
    refine ⟨d,m,e,u,⟨req,s0,s1,s2,s3,draw,poll,reset,pre,addr⟩,?_,rest⟩
    simpa only [userFetchToMid, bind, EStateM.bind, addr] using bad

/-- A readable aligned instruction at the actual pre-state excludes
a prefix fault, including a failure of userMid. -/
theorem no_fetchFault_of_word {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (h : FetchHyp s c acc) (aligned : s.regs._PC.toNat % 4 = 0)
    {w : BitVec 32} (word : fetchWord? s s.regs._PC = some w) :
    ¬ FetchStageFault s t := by
  intro fault
  obtain ⟨d,m,e,u,reach,bad,_⟩ := fetchPrefix h.exec.1 fault
  obtain ⟨f,x,b,reach',fetch,mid⟩ := fetchSuccess h reach aligned word
  obtain ⟨req,s0,s1,s2,s3,draw,poll,reset,pre,addr⟩ := reach
  obtain ⟨_,_,_,_,_,draw',poll',reset',pre',addr'⟩ := reach'
  rw [draw] at draw'; cases draw'
  rw [poll] at poll'; cases poll'
  rw [reset] at reset'; cases reset'
  rw [pre] at pre'; cases pre'
  rw [addr] at addr'; cases addr'
  simp only [bind, EStateM.bind, fetch, mid, pure, EStateM.pure] at bad
  cases bad

private theorem fetchCases {s m : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {d : __InstrEnc × BitVec 32} (h : FetchHyp s c acc)
    (aligned : s.regs._PC.toNat % 4 = 0) (reach : ReachFetch s m d) :
    (∃ w, fetchWord? s s.regs._PC = some w) ∨
    (FetchScopeNS m ∧ cfgAt m m.regs._PC = some c ∧
     (∀ a ∈ (translate c (memOf m) fetchAccess m.regs._PC).alts, ∃ k l, a.outcome = .fault k l) ∧
     (∀ a ∈ (translate c (memOf m) fetchAccess m.regs._PC).alts,
        ∀ k l, a.outcome = .fault k l → a.update = none)) := by
  have fa : Arch.S3Fetch.Facts := inferInstance
  have access := fa.ifetchAcc_access h.hacc
  have noRes := h.noResidual
  cases h.tr with
  | mapped sc _ allOk =>
    obtain ⟨a, eq⟩ := List.length_eq_one_iff.mp (fa.singleAlt _ _ _ _ noRes)
    obtain ⟨pa,attrs,ng,gp,ok,mmio,_,back⟩ := allOk a (by rw [eq]; simp)
    have result : okResult (translate c (memOf s) fetchAccess s.regs._PC) =
        some (pa,a.update) := by
      rw [← access, okResult, eq]
      cases a; simp only at ok; simp [ok]
    exact .inl ⟨_,fa.fetchWord_readWordLE s _ c pa a.update sc.cfg aligned result mmio back⟩
  | fault k l sc _ allFault =>
    obtain ⟨_,mem,_,regs⟩ := Step.S3ExecChain.Facts.reachFetch_step h.exec reach
    have pc : m.regs._PC = s.regs._PC := by rw [regs]; rfl
    have configs := fun v => fa.cfgAt_pref s m
      (_update_EDSCR_Type_PipeAdv (Exception.edscrB s.regs) 1#1) v regs
    have cfg : cfgAt m m.regs._PC = some c := by rw [configs, pc]; exact sc.cfg
    have same := prefixFrame h.exec.1 reach
    have fscope : Arch.S3Fetch.FetchScopeF s :=
      ⟨h.ready.el0,h.ready.aarch64,h.hnoIllegal,aligned,h.ready.cfg.debugOff.mdscr.1,acc,c,h.hacc,sc⟩
    obtain ⟨el,a64,il,al,ss,scope⟩ := fa.fetchScopeF_of_same same
      (fa.fetchScopeF_ss _ true (fa.fetchScopeF_it _ false (fa.fetchScopeF_pipe s fscope)))
    have scopeM : FetchScopeNS m := ⟨el,a64,il,al,ss,scope⟩
    have tr : translate c (memOf m) fetchAccess m.regs._PC =
        translate c (memOf s) (accessOf acc true) s.regs._PC := by
      unfold memOf; rw [pc,mem,access]
    rw [← tr] at allFault noRes
    exact .inr ⟨scopeM,cfg,(fun a ha => ⟨k,l,allFault a ha⟩),
      fun a ha i j eq => fa.faultNoUpdate _ _ _ _ a i j ha eq noRes⟩

/-- The actual successful fetch identifies the word at the original PC. -/
theorem word_of_fetch {s m f : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {d fetched : __InstrEnc × BitVec 32} (h : FetchHyp s c acc)
    (aligned : s.regs._PC.toNat % 4 = 0) (reach : ReachFetch s m d)
    (fetch : __FetchInstr s.regs._PC m = .ok fetched f) :
    fetched.1 = .__A64 ∧ fetchWord? s s.regs._PC = some fetched.2 := by
  rcases fetchCases h aligned reach with ⟨w,word⟩ | ⟨scope,cfg,faults,noUpd⟩
  · obtain ⟨_,_,_,reach',fetch',_⟩ := fetchSuccess h reach aligned word
    obtain ⟨req,s0,s1,s2,s3,draw,poll,reset,pre,addr⟩ := reach
    obtain ⟨_,_,_,_,_,draw',poll',reset',pre',addr'⟩ := reach'
    rw [draw] at draw'; cases draw'
    rw [poll] at poll'; cases poll'
    rw [reset] at reset'; cases reset'
    rw [pre] at pre'; cases pre'
    rw [addr] at addr'; cases addr'
    rw [fetch] at fetch'; cases fetch'
    exact ⟨rfl,word⟩
  · obtain ⟨ready,_,_,regs⟩ := Step.S3ExecChain.Facts.reachFetch_step h.exec reach
    have pc : m.regs._PC = s.regs._PC := by rw [regs]; rfl
    have quiet := IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.S3El3TrapHandoffs.catchQuiet_of_off m m ready.1.off ⟨rfl,rfl,rfl,rfl⟩
    obtain ⟨_,bad,_⟩ := IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.S3Fetch.fetchFault_entry_cut_lvl m ready.1.user
      (Arch.S3Fetch.Facts.haltedAt_of_off ready.1.off) scope.softwareStepOff
      ready.1.off.speIdle quiet scope c cfg faults noUpd
      (by rw [regs]; exact h.syncCfg) ready.2 (by rw [regs]; rfl)
    rw [pc,fetch] at bad
    cases bad

/-- The actual fetch may fault on any retry. In the residual-free
translation profile the fault has no leaf update. -/
theorem fetchFault_projection_orClear {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (p : SaveFeatures s) (h : FetchHyp s c acc) (aligned : s.regs._PC.toNat % 4 = 0)
    (host : c.regime = .Regime_EL20) (fault : FetchStageFault s t) :
    SavedOrClear s t ∧ (∀ v, cfgAt t v = cfgAt s v) ∧ t.mem = s.mem := by
  obtain ⟨d,m,e,u,reach,bad,rest⟩ := fetchPrefix h.exec.1 fault
  rcases fetchCases h aligned reach with ⟨w,word⟩ | ⟨scopeM,cfg,faults,noUpd⟩
  · exact (no_fetchFault_of_word h aligned word fault).elim
  · have fa : Arch.S3Fetch.Facts := inferInstance
    obtain ⟨ready,mem,_,regs⟩ := Step.S3ExecChain.Facts.reachFetch_step h.exec reach
    have pc : m.regs._PC = s.regs._PC := by rw [regs]; rfl
    have configs := fun v => fa.cfgAt_pref s m
      (_update_EDSCR_Type_PipeAdv (Exception.edscrB s.regs) 1#1) v regs
    have pm : SaveFeatures m := by
      constructor <;> rw [regs]
      · exact p.el
      · exact p.dit
      · exact p.ssbs
      · exact p.bti
    obtain ⟨z,y,fetch,done,saved,config,bytes⟩ := faultEntry pm ready scopeM cfg host faults noUpd
      (by rw [regs]; exact h.syncCfg) (by rw [regs]; rfl)
    rw [pc] at fetch
    simp only [bind, EStateM.bind, fetch, EStateM.Result.error.injEq, Error.User.injEq] at bad
    obtain ⟨rfl,rfl⟩ := bad
    have handled := IsaWitness.Std.Cycle.Proof.execHandler_taken d z
    rcases rest with ⟨v,ok,endOk⟩ | ⟨_,_,err,_⟩
    · rw [handled] at ok; cases ok
      rw [done] at endOk; cases endOk
      refine ⟨?_,fun v => (config v).trans (configs v),bytes.trans mem⟩
      have proj : projRegs m = projRegs s := by unfold projRegs; rw [regs]; rfl
      obtain ⟨nz,pr,dit,ssbs,bt,il'⟩ := saved
      rw [regs] at dit ssbs bt il'
      exact ⟨nz,pr.trans proj,dit,ssbs,bt,il'⟩
    · simp only [bind, EStateM.bind, handled, done] at err
      cases err

/-- `fetchFault_projection_orClear` from BTYPE 0. -/
theorem fetchFault_projection {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (p : SaveProfile s) (h : FetchHyp s c acc) (aligned : s.regs._PC.toNat % 4 = 0)
    (host : c.regime = .Regime_EL20) (fault : FetchStageFault s t) :
    SavedAt s t ∧ (∀ v, cfgAt t v = cfgAt s v) ∧ t.mem = s.mem :=
  (fetchFault_projection_orClear p.features h aligned host fault).imp_left (·.exact p.zero)

end IsaWitness.Release.Export.FaultProjection
end
