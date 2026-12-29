/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Arch.Export.WriteCallPlan
import IsaWitness.ModelIface.Core.Export.SailLib
public import IsaWitness.Release.Export.SveV1Closed
public import IsaWitness.Release.Export.KitStoreUGpr
public import IsaWitness.Release.Export.TwoRunScalarStore
public import IsaWitness.Release.Export.TwoRunScalarLoad
public import IsaWitness.Release.Export.TwoRunWalkLoadPost
public import IsaWitness.Release.Export.FormsStepLoadStoreOrderedA
public import IsaWitness.Release.Export.FormsStepSysSimple
public import IsaWitness.Release.Export.FormsStepSysBarriers

/-! What LDAR, LDAPR and STLR (also for one byte and for two), DMB and ISB do for ONE thread. At an address that is a multiple of the size, LDAR and LDAPR
read as a plain load does, and STLR writes as a plain store does. DMB changes no register and no memory. ISB neither, apart from what the processor's
profiling and branch recording may note. Nothing here says what another thread sees, in which order. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.TwoRunOrdered
open IsaWitness.Forms.Impl.Forms IsaWitness.Forms.Impl.Forms.LoadStore.Ordered
open IsaWitness.Forms.Impl.LdstKit
open ArmFull
set_option autoImplicit false

theorem ldar_program (x : LDAR.Fields) :
    LDAR.execSpec.prog x = orderedLoadProg (LDAR.dsz x) (LDAR.dsz x) false x.Rn x.Rt := rfl

theorem acquireSC (tc : Bool) (D : AccessDescriptor) (r : Regs) :
    (IsaWitness.Forms.Impl.Mem.accAcqRel0 .MemOp_LOAD tc D r).acqsc = true := rfl

open IsaWitness.Std
open IsaWitness.Release.Export.KitLdpPost
open IsaWitness.Release.Export.SvebM1b
open IsaWitness.Forms.Impl.Forms.AddSubShift (writeX64)
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

def acquireAcc (rcpc tc : Bool) (D : AccessDescriptor) (r : Regs) : AccessDescriptor :=
  if rcpc then IsaWitness.Forms.Impl.Mem.accLDAcqPC0 tc D r
  else IsaWitness.Forms.Impl.Mem.accAcqRel0 .MemOp_LOAD tc D r

def acquireBody (rcpc : Bool) (sz rs : Nat) (rn rt : BitVec 5) : Prog :=
  if rcpc then rcpcLoadProg sz rs rn rt else orderedLoadProg sz rs false rn rt

theorem acquireReady {s : State} {va : BitVec 64} {n : Nat} {tc : Bool}
    {D : AccessDescriptor} {r : Regs} (rcpc : Bool) (er : s.regs = r)
    (h : Leak.ReadReady s va
      (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tc D r) n false)
    (al : Mem.Store.isAligned va n = true) :
    Leak.ReadReady s va (acquireAcc rcpc tc D r) n false := by
  obtain ⟨c, plan, sc, _, mem, sz, pair, all, ok, planOk, backed, be, _, low, bit⟩ := h
  have ins : ∀ a, Translate.InScope s a
      (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tc D r) c →
      Translate.InScope s a (acquireAcc rcpc tc D r) c := by
    intro a x
    have el : r.PSTATE.EL = 0#2 := er ▸ x.execEL0
    cases rcpc <;> exact ⟨x.cfg, el, x.nonsecure, x.kind, x.plain, x.s1on,
      x.execEL0, x.aarch64, x.aa64el0, x.noA32, x.curSS, x.noSPE, x.debugQuiet, x.descMem⟩
  refine ⟨c, plan, ins va sc, ?_, mem, sz, pair, fun i hi => ins _ (all i hi),
    ok, ?_, backed, ?_, fun _ => al, low, bit⟩
  · cases rcpc <;> exact ⟨.inl rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases rcpc <;> exact planOk
  · cases rcpc <;> exact be

theorem acquirePrefix (rcpc : Bool) (sz rs : Nat) (rn rt : BitVec 5) (s : State)
    (sp : rn.toNat = 31 → spBad s.regs = false) :
    ∃ st D, st.regs = s.regs ∧ st.mem = s.mem ∧
      (acquireBody rcpc sz rs rn rt).run s =
        (Prog.call (fun _ => Call.mem (.read (baseVal rn s.regs) (dbytes sz)
          (acquireAcc rcpc (rn.toNat != 31) D s.regs))) fun d =>
            setX rt (loadVal sz rs false (Sail.BitVec.castWidth d))
              (speExtendedTail 1 0 0 true)).run st := by
  have start : ∃ u, u.regs = s.regs ∧ u.mem = s.mem ∧
      (acquireBody rcpc sz rs rn rt).run s =
      (IsaWitness.Forms.Impl.Mem.accDescProg (acquireAcc rcpc (rn.toNat != 31)) fun acc =>
        baseProg rn fun addr => Prog.call (fun _ => Call.mem (.read addr (dbytes sz) acc))
          fun d => setX rt (loadVal sz rs false (Sail.BitVec.castWidth d))
            (speExtendedTail 1 0 0 true)).run u := by
    cases rcpc
    · obtain ⟨a, ha, ra, ma⟩ := run_bump 4430 s
      obtain ⟨b, hb, rb, mb⟩ := run_bump 4431 a
      obtain ⟨u, hu, ru, mu⟩ := run_bump 4432 b
      refine ⟨u, ru.trans (rb.trans ra), mu.trans (mb.trans ma), ?_⟩
      unfold acquireBody
      simp only [Bool.false_eq_true, ↓reduceIte, orderedLoadProg, ha, hb, hu]
      rfl
    · obtain ⟨a, ha, ra, ma⟩ := run_bump 4397 s
      refine ⟨a, ra, ma, ?_⟩
      unfold acquireBody
      simp only [↓reduceIte, rcpcLoadProg, ha]
      rfl
  obtain ⟨u, ru, mu, start⟩ := start
  obtain ⟨D, a, ha, ra, ma⟩ := run_choose 769 (Undef.model ModelGen.AccessDescriptor)
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor u
  obtain ⟨b, hb, rb, mb⟩ := run_skip IsaWitness.Forms.Impl.Mem.accSites a
  have eq := rb.trans (ra.trans ru)
  obtain ⟨st, hs, rs', ms⟩ := run_baseProg rn b (fun h => by rw [eq]; exact sp h)
  refine ⟨st, D, rs'.trans eq, ms.trans (mb.trans (ma.trans mu)), ?_⟩
  rw [start, IsaWitness.Forms.Impl.Mem.accDescProg, ha, hb, IsaWitness.Std.Prog.run_peek, hs, eq]

theorem acquireFinish (sz rs : Nat) (rt : BitVec 5) (d : BitVec (dbytes sz * 8)) (t : State)
    (idle : Register.SPESampleInFlight.get t.regs = false) :
    ∃ b, (setX rt (loadVal sz rs false (Sail.BitVec.castWidth d))
      (speExtendedTail 1 0 0 true)).run t = .ok () b ∧ b.mem = t.mem ∧
      b.regs = KitLoad.loadRegs rt (loadVal sz rs false (Sail.BitVec.castWidth d)) t.regs := by
  have off (v : BitVec 64) : Register.SPESampleInFlight.get (writeX64 rt v t.regs) = false := by
    unfold writeX64
    split <;> exact idle
  simp only [setX, IsaWitness.Std.Prog.run_setRegs, speExtendedTail, IsaWitness.Std.Prog.run_test, off, Bool.false_eq_true,
    ↓reduceIte, IsaWitness.Std.Prog.run_done, KitLoad.loadRegs]
  exact ⟨_, rfl, rfl, rfl⟩

theorem ldarb_program (x : LDARB.Fields) :
    LDARB.execSpec.prog x = orderedLoadProg 8 32 false x.Rn x.Rt := rfl

theorem ldarh_program (x : LDARH.Fields) :
    LDARH.execSpec.prog x = orderedLoadProg 16 32 false x.Rn x.Rt := rfl

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
open Mem.Store
open IsaWitness.Release.Export.KitMem
open IsaWitness.Release.Export.KitStore
open IsaWitness.Std.Translate

theorem stlr_program (x : STLR.Fields) :
    STLR.execSpec.prog x = orderedStoreProg (STLR.dsz x) false x.Rn x.Rt 0 := rfl

def releaseAcc (tc : Bool) (D : AccessDescriptor) (r : Regs) :=
  IsaWitness.Forms.Impl.Mem.accAcqRel0 .MemOp_STORE tc D r

theorem releaseSC (tc : Bool) (D : AccessDescriptor) (r : Regs) :
    (releaseAcc tc D r).relsc = true := rfl

theorem releasePrefix (sz : Nat) (rn rt : BitVec 5) (s : State)
    (sp : rn.toNat = 31 → spBad s.regs = false) :
    ∃ st D, st.regs = s.regs ∧ st.mem = s.mem ∧
      (orderedStoreProg sz false rn rt 0).run s =
        (Prog.call (fun _ => Call.mem (.write (baseVal rn s.regs) (dbytes sz)
          (releaseAcc (rn.toNat != 31) D st.regs)
          (Sail.BitVec.castWidth (storeData sz rt s.regs)))) fun _ =>
            speExtendedTail 1 0 0 false).run st := by
  obtain ⟨a, ha, ra, ma⟩ := run_bump 4430 s
  obtain ⟨b, hb, rb, mb⟩ := run_bump 4431 a
  obtain ⟨u, hu, ru, mu⟩ := run_bump 4432 b
  obtain ⟨D, e, he, re, me⟩ := run_choose 769 (Undef.model ModelGen.AccessDescriptor)
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor u
  obtain ⟨f, hf, rf, mf⟩ := run_skip IsaWitness.Forms.Impl.Mem.accSites e
  have eq := rf.trans (re.trans (ru.trans (rb.trans ra)))
  obtain ⟨st, hs, rs, ms⟩ := run_baseProg rn f (fun h => by rw [eq]; exact sp h)
  refine ⟨st, D, rs.trans eq, ms.trans (mf.trans (me.trans (mu.trans (mb.trans ma)))), ?_⟩
  have here (x : BitVec 64) : Sail.BitVec.addInt x 0 = x := BitVec.add_zero x
  simp only [orderedStoreProg, ha, hb, hu, Bool.false_eq_true, ↓reduceIte,
    IsaWitness.Forms.Impl.Mem.accAcqRelProg, IsaWitness.Forms.Impl.Mem.accDescProg,
    he, hf, IsaWitness.Std.Prog.run_peek, hs, rs, eq, here, releaseAcc]
  rfl

set_option maxHeartbeats 160000
theorem entryOk {s : State} {va : BitVec 64} {c : Cfg} {x : Nat × Option LeafUpdate}
    (hc : cfgAt s va = some c) (h : writeAt? s va true = some x) :
    okResult (translate c (memOf s) ⟨false,false,true,true⟩ va) = some x := by
  rw [writeAt?, hc] at h
  exact h

theorem chunksOfOk {tr : Translate.Result} {pa n : Nat} {u : Option LeafUpdate}
    (ok : okResult tr = some (pa,u))
    (mm : ∀ i < n, isMMIO (pa + i) = false)
    (bound : pa + n ≤ 2^56) :
    ∀ alt ∈ tr.alts, ∃ a attrs ng gp, alt.outcome = .ok a attrs ng gp ∧
      (∀ i < n, isMMIO (a + i) = false) ∧ a + n ≤ 2^56 := by
  obtain ⟨attrs, ng, gp, alts⟩ := IsaWitness.Shim.IsaWitness.Std.UserView.okResult_singleton tr pa u ok
  intro alt ha
  rw [alts, List.mem_singleton] at ha
  subst alt
  exact ⟨pa, attrs, ng, gp, rfl, mm, bound⟩

/-- With a write plan, the aligned translation of the first byte has one outcome. -/
theorem releaseOutcome {s : State} {va : BitVec 64} {n : Nat} {c : Cfg} {plan : List (Nat × Option LeafUpdate)}
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hc : cfgAt s va = some c) (al : isAligned va n = true)
    (hp : writePlan s va n = some plan) :
    ∃ x, okResult (translate c (memOf s) ⟨false,false,true,true⟩ va) = some x := by
  have pos : 0 < n := by omega
  unfold writePlan at hp
  rw [al] at hp
  have h := mapM_some_getD _ _ _ (0,none) hp 0 (by simpa using pos)
  simp only [List.getElem_range, BitVec.add_zero] at h
  exact ⟨_, entryOk hc h⟩

/-- Each alternative for the aligned translation covers the bytes in the write plan. -/
theorem releaseChunks {s : State} {va : BitVec 64} {n : Nat} {c : Cfg}
    {plan : List (Nat × Option LeafUpdate)}
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (hc : cfgAt s va = some c) (al : isAligned va n = true)
    (hp : writePlan s va n = some plan)
    (mm : ∀ p ∈ plan, isMMIO p.1 = false)
    (bound : ∀ p ∈ plan, p.1 + 1 ≤ 2^56) :
    ∀ alt ∈ (translate c (memOf s) ⟨false,false,true,true⟩ va).alts,
      ∃ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp ∧
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2^56 := by
  have pos : 0 < n := (show ∀ k : Nat, k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 16 → 0 < k from by intro k hk; rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide) n hn
  have len := Leak.PlanProof.write_length hp
  unfold writePlan at hp
  rw [al] at hp
  have entry (i : Nat) (hi : i < n) :
      writeAt? s (va + BitVec.ofNat 64 i) true = some (plan.getD i (0,none)) := by
    have h := mapM_some_getD _ _ _ (0,none) hp i (by simpa using hi)
    simpa only [List.getElem_range] using h
  have zero := entry 0 pos
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at zero
  generalize eq : plan.getD 0 (0,none) = pair at zero
  obtain ⟨pa, u⟩ := pair
  have ok := entryOk hc zero
  have mem (i : Nat) (hi : i < n) : (pa + i,u) ∈ plan := by
    obtain ⟨cfg, out⟩ := translateLane hn s va c ⟨false,false,true,true⟩ hc (beq_iff_eq.mp al) pa u ok i hi
    have e := Option.some.inj (out.symm.trans (entryOk cfg (entry i hi)))
    have hi' : i < plan.length := len.symm ▸ hi
    rw [e, List.getD, List.getElem?_eq_getElem hi', Option.getD_some]
    apply List.getElem_mem
  have h : pa + (n-1) + 1 ≤ 2^56 := bound _ (mem (n-1) (Nat.sub_lt pos (by decide)))
  rw [Nat.add_assoc, Nat.sub_add_cancel pos] at h
  have all (i : Nat) (hi : i < n) : isMMIO (pa + i) = false :=
    mm (pa + i, u) (mem i hi)
  exact chunksOfOk (tr := translate c (memOf s) ⟨false,false,true,true⟩ va) (pa := pa)
    (u := u) (n := n) ok all h

set_option maxHeartbeats 4500000

/-- An aligned store of 1 to 16 bytes from general registers. When the translation has one outcome, the final memory is a function of it,
whatever the order bits of the access say. -/
theorem storeByOutcome {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n pa : Nat} {u : Option LeafUpdate}
    (ins : InScope s va acc c) (gpr : acc.acctype = .AccessType_GPR) (single : acc.atomicop = false) (M : MemPremises s)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (al : isAligned va n = true)
    (le : runVal (ArmFull.Functions.BigEndian acc.acctype) s = some false)
    (ok : okResult (translate c (memOf s) (accessOf acc true) va) = some (pa, u))
    (chunks : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ a attrs ng gp, alt.outcome = .ok a attrs ng gp ∧ (∀ i < n, isMMIO (a + i) = false) ∧ a + n ≤ 2^56)
    (v : BitVec (n * 8)) :
    ∃ t, (Mem.Call.write va n acc v).run s = .ok () t ∧ t.regs = s.regs ∧
      t.mem = storeBytes (applyUpdate c.ee s.mem u) pa (BitVec.cast (Nat.mul_comm _ _) v) := by
  have quantity : inQuantity16 va n :=
    IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts.inQuantity16_of_aligned size al
  obtain ⟨_, t, run, alt, mem, a, _, _, _, out, regs, eq, _⟩ :=
    IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreOrd.Facts.memSet2_alignedTransfer_run (s := s) (va := va) (acc := acc) (c := c) (n := n)
      false false v ins (.inl gpr) single M size al quantity (by simp) le chunks (by rw [gpr]; rfl)
  obtain ⟨_, _, _, alts⟩ := IsaWitness.Shim.IsaWitness.Std.UserView.okResult_singleton _ pa u ok
  rw [alts, List.mem_singleton] at mem
  subst alt
  cases out
  refine ⟨t, ?_, regs, eq⟩
  change ArmFull.Functions.Mem_set__2 va n acc false false (Sail.BitVec.castWidth v) s = _
  rw [IsaWitness.ModelIface.Core.Export.sailLibLaws.castWidth_eq]
  exact run

/-- Run the release call with its own descriptor. The same write plan as for
a plain store gives the same final bytes. The event traces may differ. -/
theorem releasePost {s : State} {va : BitVec 64} {n : Nat} {tc : Bool} {D : AccessDescriptor}
    (ready : Leak.WriteReady s va
      (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false tc D s.regs) n false false)
    (al : isAligned va n = true) (v : BitVec (n * 8)) :
    ∃ t, (Mem.Call.write va n (releaseAcc tc D s.regs) v).run s = .ok () t ∧
      PlannedWritePost s va n v t := by
  obtain ⟨plain, runPlain, post⟩ := writeCall_post ready rfl rfl al v
  obtain ⟨c, plan, sc, _, M, size, _, _, eq, ok, le, _⟩ := ready
  let acc := releaseAcc tc D s.regs
  have ins : InScope s va acc c :=
    ⟨sc.cfg, sc.execEL0, sc.nonsecure, sc.kind, sc.plain, sc.s1on,
      sc.execEL0, sc.aarch64, sc.aa64el0, sc.noA32, sc.curSS, sc.noSPE, sc.debugQuiet, sc.descMem⟩
  have chunks := releaseChunks size sc.cfg al eq ok.1 ok.2.1
  obtain ⟨⟨pa, u⟩, one⟩ := releaseOutcome size sc.cfg al eq
  obtain ⟨t, run, regs, mem⟩ := storeByOutcome (acc := acc) ins rfl rfl M size al le one chunks v
  obtain ⟨p, runP, _, memP⟩ := storeByOutcome sc rfl rfl M size al le one chunks v
  rw [runPlain] at runP
  cases runP
  have same := mem.trans memP.symm
  have cfg : ∀ a, cfgAt t a = cfgAt plain a := fun a =>
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
      plain t a (regs.trans post.1.symm)
  have bytes := IsaWitness.Cycle.Proof.User.Translation.el0ReadByte_of_cfg cfg same
  refine ⟨t, run, regs, fun dis na => ?_⟩
  obtain ⟨frame, own⟩ := post.2 dis na
  exact ⟨fun a low out => (bytes a).trans (frame a low out),
    fun j hj => (bytes _).trans (own j hj)⟩

theorem stlrb_program (x : STLRB.Fields) :
    STLRB.execSpec.prog x = orderedStoreProg 8 false x.Rn x.Rt 0 := rfl

theorem stlrh_program (x : STLRH.Fields) :
    STLRH.execSpec.prog x = orderedStoreProg 16 false x.Rn x.Rt 0 := rfl

theorem ldapr_program (x : LDAPR.Fields) :
    LDAPR.execSpec.prog x = rcpcLoadProg (LDAPR.dsz x) (LDAPR.dsz x) x.Rn x.Rt := rfl

theorem ldaprb_program (x : LDAPRB.Fields) :
    LDAPRB.execSpec.prog x = rcpcLoadProg 8 32 x.Rn x.Rt := rfl

theorem ldaprh_program (x : LDAPRH.Fields) :
    LDAPRH.execSpec.prog x = rcpcLoadProg 16 32 x.Rn x.Rt := rfl

theorem barrierRun (barrier : Barrier) (s : State) :
    ∃ t, (Call.barrier barrier).run s = .ok () t ∧ t.regs = s.regs ∧ t.mem = s.mem :=
  ⟨_, rfl, rfl, rfl⟩

theorem dmb_program (x : System.Dmb.Fields) :
    (System.callBody System.Dmb.operation).prog x =
      Prog.call (fun _ => System.dmbCall x.crm) (fun _ => Prog.done) := rfl

theorem dmb_run (x : System.Dmb.Fields) (s : State) :
    ∃ t, ((System.callBody System.Dmb.operation).prog x).run s = .ok () t ∧
      t.regs = s.regs ∧ t.mem = s.mem := by
  rw [dmb_program, System.dmbCall]
  cases System.dmbParts x.crm
  exact ⟨_, rfl, rfl, rfl⟩

theorem isb_program (x : System.Isb.Fields) :
    System.Isb.exec.prog x = System.IsbBody.prog := rfl

/-- Both optional profiling calls are retained. -/
theorem isb_run (s : State) (K : State → Prop)
    (start : ∀ u : State, u.regs = s.regs → u.mem = s.mem → K u)
    (preserve : ∀ u op, K u → ∃ t, (Call.profile op).run u = .ok () t ∧ K t) :
    ∃ t, System.IsbBody.prog.run s = .ok () t ∧ K t := by
  have spe (u : State) (h : K u) :
      ∃ t, (System.IsbBody.spe Prog.done).run u = .ok () t ∧ K t := by
    rw [System.IsbBody.spe, IsaWitness.Std.Prog.run_test]
    split
    · obtain ⟨t, run, kt⟩ := preserve u (.speOnIsb u.regs._PC) h
      exact ⟨t, (run_call System.IsbBody.speRecord (fun _ => Prog.done) u () t run).trans
        (IsaWitness.Std.Prog.run_done t), kt⟩
    · exact ⟨u, IsaWitness.Std.Prog.run_done u, h⟩
  obtain ⟨u, run, er, em⟩ := barrierRun (.Barrier_ISB ()) s
  rw [System.IsbBody.prog, run_call _ _ _ _ _ run, IsaWitness.Std.Prog.run_test]
  split
  · obtain ⟨t, step, kt⟩ := preserve u (.brbeBranch .BranchType_DIR false
      (Sail.BitVec.addInt u.regs._PC 4)) (start u er em)
    rw [run_call System.IsbBody.branchRecord _ _ _ _ step]
    exact spe t kt
  · exact spe u (start u er em)

end IsaWitness.Release.Export.TwoRunOrdered
end
