/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.UserSveReady
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.InstrFrame.Reach
public import IsaWitness.ModelIface.Arch.Export.C3
public import IsaWitness.ModelIface.Arch.Export.UserAttrs
import IsaWitness.ModelIface.Step.Export.TwoRunMidSubclass
import IsaWitness.ModelIface.Step.Export.C2
import IsaWitness.ModelIface.Step.Export.S3ExecChain
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Core.Export.InstrFrameFacts
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.SpePre
import IsaWitness.ModelIface.Arch.Export.Pmu
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved

@[expose] public noncomputable section
namespace IsaWitness.Release.Export.TwoRunReachExec
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Std.Cycle IsaWitness.Std.SveV1 IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.ModelIface.Model IsaWitness.ModelIface.Step.S3ExecChain
open IsaWitness.Std.UserView.LocAlg IsaWitness.Std.SummaryPhase0
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 30000
attribute [local instance] stepSupplier

/-- The successful fetch may only set AF at a descriptor read by the walk.
The same update is valid at every VA with defined translation controls. -/
structure FetchUpdate (s m : State) (c : Translate.Cfg) (alt : Alt) : Prop where
  chosen : alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts
  mapped : ∃ pa a ng gp, alt.outcome = .ok pa a ng gp
  bytes : m.mem = applyUpdate c.ee s.mem alt.update
  reads : ∀ u ∈ alt.update.toList,
    u.addr ∈ (translate c (memOf s) fetchAccess s.regs._PC).reads
  afOnly : ∀ u ∈ alt.update.toList, c.ha = true ∧ leafUpdate u.addr u.old true false = some u
  outside : ∀ p, (∀ u ∈ alt.update.toList, p < u.addr ∨ u.addr + 8 ≤ p) →
    m.mem.get? p = s.mem.get? p
  valid : ∀ {va cfg}, cfgAt s va = some cfg →
    ValidUpdates (memOf s) cfg alt.update.toList ∧
      memOf m = applyUs cfg.ee (memOf s) alt.update.toList

private theorem updateOfAlt {s m : State} {c : Translate.Cfg} {alt : Alt}
    (cfg : cfgAt s s.regs._PC = some c)
    (chosen : alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts)
    (mapped : ∃ pa a ng gp, alt.outcome = .ok pa a ng gp)
    (bytes : m.mem = applyUpdate c.ee s.mem alt.update) : FetchUpdate s m c alt := by
  have flags : ∀ u ∈ alt.update.toList, c.ha = true ∧ leafUpdate u.addr u.old true false = some u := by
    intro u hu
    have eq : alt.update = some u := by simpa using hu
    obtain ⟨_,_,_,af,db,access,dirty,leaf⟩ :=
      IsaWitness.Export.C3.walkUpdateIsFlags _ _ _ _ _ _ chosen eq
    cases db
    · cases af
      · simp [leafUpdate] at leaf
      · exact ⟨access rfl,leaf⟩
    · exact Bool.false_ne_true (dirty rfl).1 |>.elim
  refine ⟨chosen,mapped,bytes,?_,flags,?_,?_⟩
  · intro u hu
    have eq : alt.update = some u := by simpa using hu
    exact (IsaWitness.Export.C3.walkUpdateIsFlags _ _ _ _ _ _ chosen eq).2.1
  · intro p hp
    rw [bytes]
    cases eq : alt.update with
    | none => rfl
    | some u => exact IsaWitness.Export.C3.updateBytesFrame _ _ _ _ (hp u (by simp [eq]))
  · intro va c' cfg'
    obtain ⟨_,ee,ha,_⟩ := IsaWitness.Export.C3.cfgAtSharedWalkControls _ _ _ _ _ cfg cfg'
    cases eq : alt.update with
    | none =>
      rw [eq] at bytes
      refine ⟨by simp [ValidUpdates], ?_⟩
      unfold memOf; rw [bytes]; rfl
    | some u =>
      rw [eq] at bytes
      obtain ⟨al,_,old,_⟩ := IsaWitness.Export.C3.walkUpdateIsFlags _ _ _ _ _ _ chosen eq
      obtain ⟨access,leaf⟩ := flags u (by simp [eq])
      refine ⟨⟨?_,?_⟩,?_⟩
      · intro v hv
        have : v = u := by simpa using hv
        subst v
        rw [← ee, ← ha, access]
        exact ⟨al,old,false,by simp,leaf⟩
      · simp
      · unfold memOf; rw [bytes, ← ee]
        exact IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts.memOf_applyUpdate (hMF := inferInstance)
          c.ee s.mem u

open IsaWitness.Std.ArchFacts

def reachFp : Footprint := prefixFp ++ fetchFp ++ userMidFp

structure ReachFrame (s m : State) (c : Translate.Cfg) : Prop where
  ready : CycleExecReady m
  projected : projRegs m = projRegs s
  pstate : m.regs.PSTATE = s.regs.PSTATE
  pc : m.regs._PC = s.regs._PC
  control : ∀ v, cfgAt m v = cfgAt s v
  memory : ∃ alt, FetchUpdate s m c alt
  agree : ∀ {ls : List Loc}, (∀ l ∈ ls, ∀ w ∈ reachFp, w.overlaps l = false) →
    Agree ls s.regs m.regs
  guarded : Register.InGuardedPage.get m.regs = fetchGuarded s s.regs._PC
  pipe : Register._EDSCR.get m.regs =
    _update_EDSCR_Type_PipeAdv (IsaWitness.Std.Exception.edscrB s.regs) 1#1
  compatible : Register.BTypeCompatible.get m.regs = false
  subclass : Register.SPESampleSubclass.get m.regs = Register.SPESampleSubclass.get s.regs
  events : Register.SPESampleEvents.get m.regs = Register.SPESampleEvents.get s.regs

/-- Normalize the external debug bits and the pipe-advance flag before comparing. -/
def pipeValue (r : Regs) : BitVec 32 :=
  _update_EDSCR_Type_PipeAdv (IsaWitness.Std.Exception.edscrB r) 1#1

theorem ReachFrame.pipe_eq {s m s' m' : State} {c c' : Translate.Cfg}
    (h : ReachFrame s m c) (h' : ReachFrame s' m' c')
    (eq : pipeValue s.regs = pipeValue s'.regs) :
    Register._EDSCR.get m.regs = Register._EDSCR.get m'.regs :=
  h.pipe.trans (eq.trans h'.pipe.symm)

theorem pipeValue_eq {r r' : Regs}
    (debug : Register._EDSCR.get r = Register._EDSCR.get r')
    (comm : Register.MDCCSR_EL0.get r = Register.MDCCSR_EL0.get r') :
    pipeValue r = pipeValue r' := by
  unfold pipeValue IsaWitness.Std.Exception.edscrB
  rw [debug,comm]

private theorem midFields {f m : State}
    (frame : Footprint.restore userMidFp f.regs m.regs = f.regs) :
    projRegs m = projRegs f ∧ m.regs.PSTATE = f.regs.PSTATE ∧ m.regs._PC = f.regs._PC ∧
    Register.InGuardedPage.get m.regs = Register.InGuardedPage.get f.regs ∧
    Register._EDSCR.get m.regs = Register._EDSCR.get f.regs ∧
    Register.BTypeCompatible.get m.regs = Register.BTypeCompatible.get f.regs := by
  unfold projRegs
  rw [← frame]
  simp only [userMidFp, Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy]
  exact ⟨rfl,trivial,trivial,rfl,rfl,rfl⟩

/-- The real prefix, successful A64 fetch and userMid preserve the user
view. Hidden reads outside reachFp agree. The guard bit and debug pipe
flag have explicit post-values, even when their initial values differ. -/
theorem reachFrame {s f m : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {d : __InstrEnc × BitVec 32} {w : BitVec 32}
    (h : FetchHyp s c acc) (reach : ReachExec s f m d w) : ReachFrame s m c := by
  have agree : ∀ {ls : List Loc}, (∀ l ∈ ls, ∀ x ∈ reachFp, x.overlaps l = false) →
      Agree ls s.regs m.regs :=
    fun disj => reachExec_agree disj IsaWitness.Export.S4.s4_fetchInstr h reach
  obtain ⟨a,rf,fetch,mid⟩ := reach
  have fa : IsaWitness.ModelIface.Arch.S3Fetch.Facts := inferInstance
  obtain ⟨fr,ready,_,ar,am,_,cfg,alt,chosen,pa,attrs,ng,gp,ok,bytes,_⟩ :=
    fetchInstrOk fa.singleAlt IsaWitness.Export.S4.s4_fetchInstr h rf fetch
  obtain ⟨_,same,live,mem,_,_,_,frame⟩ := Facts.userMid_step f .__A64 w ready
  rw [mid] at same
  cases same
  obtain ⟨proj,ps,pc,guard,pipe,compat⟩ := midFields frame
  obtain ⟨subclass,events⟩ := IsaWitness.ModelIface.Step.TwoRun.userMid_subclass ready.1 mid
  refine ⟨live,proj.trans ?_,ps.trans ?_,pc.trans ?_,?_,?_,agree,guard.trans ?_,pipe.trans ?_,
    compat.trans ?_,subclass.trans ?_,events.trans ?_⟩
  · have first : projRegs f = projRegs a := by unfold projRegs; rw [fr]; rfl
    rw [first]; unfold projRegs; rw [ar]; rfl
  · rw [fr]; change a.regs.PSTATE = _; rw [ar]; rfl
  · rw [fr]; change a.regs._PC = _; rw [ar]; rfl
  · intro v
    apply IsaWitness.Export.C2.cfgAtControlLocal s m v
    apply agree
    have sep : translationControlLocs.all (fun l =>
        reachFp.all (fun x => !x.overlaps l)) = true := by decide +kernel
    intro l hl x hx
    simpa using List.all_eq_true.mp (List.all_eq_true.mp sep l hl) x hx
  · have scope : InScope s s.regs._PC acc c := by cases h.tr <;> assumption
    rw [fa.ifetchAcc_access h.hacc] at chosen
    exact ⟨alt,updateOfAlt scope.cfg chosen ⟨pa,attrs,ng,gp,ok⟩ (mem.trans bytes)⟩
  · rw [fr]
    change fetchGuarded a a.regs._PC = _
    have pa' : a.regs._PC = s.regs._PC := by rw [ar]; rfl
    unfold fetchGuarded el0FetchGuarded? memOf
    rw [pa', cfg, am]
  · rw [fr]; change Register._EDSCR.get a.regs = _; rw [ar]; rfl
  · rw [fr]; rfl
  · rw [fr]; change Register.SPESampleSubclass.get a.regs = _; rw [ar]; rfl
  · rw [fr]; change Register.SPESampleEvents.get a.regs = _; rw [ar]; rfl

/-- On reaching the decoder the pending branch flag is clear and the
instruction register contains the fetched word, independent of the draws. -/
theorem reachWord {s f m : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {d : __InstrEnc × BitVec 32} {w : BitVec 32}
    (h : FetchHyp s c acc) (reach : ReachExec s f m d w) :
    Register.__BranchTaken.get m.regs = false ∧ Register.__ThisInstr.get m.regs = w := by
  obtain ⟨a,rf,fetch,mid⟩ := reach
  have fa : IsaWitness.ModelIface.Arch.S3Fetch.Facts := inferInstance
  obtain ⟨_,ready,_⟩ := fetchInstrOk fa.singleAlt IsaWitness.Export.S4.s4_fetchInstr h rf fetch
  exact (IsaWitness.ModelIface.Step.TwoRun.userMid_fields ready.1 mid).2.2

end IsaWitness.Release.Export.TwoRunReachExec
end
