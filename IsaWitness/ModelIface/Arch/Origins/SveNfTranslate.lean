/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Translate.Defs.L2.UserClass
public import IsaWitness.ModelIface.Arch.Translate.Defs.L2.TopFull
public import IsaWitness.ModelIface.Arch.Translate.Defs.StageTail
public import IsaWitness.ModelIface.Arch.Translate.Defs.Walk
public import IsaWitness.ModelIface.Arch.Translate.Defs.TabPerms
public import IsaWitness.ModelIface.Arch.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Translate.Defs.Loop1
public import IsaWitness.ModelIface.Arch.Translate.Defs.L4Hyp
public import IsaWitness.ModelIface.Arch.Translate.Defs.L4.OP
public import IsaWitness.ModelIface.Arch.Translate.Defs.L4.MA
public import IsaWitness.ModelIface.Arch.Translate.Defs.L2.Perms
public import IsaWitness.ModelIface.Arch.Translate.Defs.L2.Loop
public import IsaWitness.ModelIface.Arch.Translate.Defs.L2.AFDB
public import IsaWitness.ModelIface.Arch.KitTranslate.SveKindsDefs
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Facts
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.OpenIgp
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
import IsaWitness.ModelIface.Arch.KitTranslate.Internal.SveEquiv
import IsaWitness.ModelIface.Arch.KitTranslate.Internal.SveScopeLift
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.UserTopAddr
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.Loop

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof
namespace IsaWitness.ModelIface.Arch.Origins.SveNf
set_option autoImplicit false
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hIgp : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
set_option linter.unusedSectionVars false

/-- `InScopeV2` without `nonfault = false ∧ firstfault = false` (covers SVE LDNF1/LDFF1). -/
structure InScopeV2NF (s : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg) : Prop where
  cfg : cfgAt s va = some c
  el0 : acc.el = EL0
  nonsecure : acc.ss = SecurityState.SS_NonSecure
  kind : TranslateKind acc.acctype
  plain : acc.transactional = false ∧ acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false
  s1on : runVal (AArch64_S1Enabled c.regime acc.acctype) s = some true
  execEL0 : s.regs.PSTATE.EL = 0#2
  aarch64 : s.regs.PSTATE.nRW = 0#1
  aa64el0 : featureAt s.regs .FEAT_AA64EL0 = true
  noA32 : featureAt s.regs .FEAT_AA32EL1 = false ∧ featureAt s.regs .FEAT_AA32EL2 = false ∧
    featureAt s.regs .FEAT_AA32EL3 = false
  curSS : runVal (CurrentSecurityState ()) s = some acc.ss
  noSPE : Register.SPESampleInFlight.get s.regs = false
  debugQuiet : (∃ g, runVal (AArch64_GenerateDebugExceptions ()) s = some g ∧
      (g = false ∨ _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)) ∧
    runVal (HaltOnBreakpointOrWatchpoint ()) s = some false
  descMem : ∀ a ∈ (translate c (memOf s) (accessOf acc true) va).reads, ∀ i < 8,
    (s.mem.get? (a + i)).isSome ∧ (a + i) >>> 16 ≠ GIC_BASE.toNat ∧
    (a + i) >>> 16 ≠ UART_BASE.toNat

/-- `StCheckPerms` over the V2 scope (decision 274). -/
def StCheckPermsV2 : Prop :=
  ∀ {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams}
    (_hyp : L4Hyp s s0 va c wp0 w) (acc : AccessDescriptor) (_scope : InScopeV2NF s va acc c)
    (aligned : Bool) (fault : FaultRecord) (ws : TTWState) (p : Permissions) (d : BitVec 64) (t :
        TablePerms),
    permRel p t →
    opRel c p d ws.permissions →
    (let attrs := c.attrs (accessOf acc aligned) d.toNat
     maRel attrs.mairByte (BitVec.ofNat 2 attrs.sh) ws.memattrs) →
    RegsRuns (AArch64_S1CheckPermissions fault c.regime ws w acc) s0
      (permissionResult c (accessOf acc aligned) d t fault)

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem checkPerms_okV2 : StCheckPermsV2 := by
  intro s s0 va c wp0 w hyp acc scope aligned fault ws p d tab relTable relLeaf attrs s1 hs1
  let a := accessOf acc aligned
  let expected := c.el0Perms tab d.toNat
  have projected := perms_from_leaf relTable relLeaf
  have controls := compute_source hyp ws acc scope.el0 scope.nonsecure
  dsimp only at projected controls
  rw [← projected] at controls
  have isDevice : (ws.memattrs.memtype == MemType.MemType_Device) = (c.attrs a d.toNat).device :=
    maRel_device attrs
  change Runs _ s1 (fun f t => Frame s1 t ∧ permissionResult c a d tab fault f)
  unfold AArch64_S1CheckPermissions
  refine Runs.bind (Runs.regsRuns controls hs1 fun p' s2 frame facts => ?_)
  obtain ⟨rd, wr, exe, overlay⟩ := facts
  have nr : (p'.r == 0#1) = !expected.r := by rw [rd, zeroOfBool]
  have nw : (p'.w == 0#1) = !expected.w := by rw [wr, zeroOfBool]
  have nx : (p'.x == 0#1) = !expected.x := by rw [exe, zeroOfBool]
  have noTags := scope.plain.2.2.1
  rcases scope.kind with data | fetch | data | data
  · have which : (acc.acctype == AccessType.AccessType_IFETCH) = false := by rw [data]; rfl
    have whichDC : (acc.acctype == AccessType.AccessType_DC) = false := by rw [data]; rfl
    have whichIC : (acc.acctype == AccessType.AccessType_IC) = false := by rw [data]; rfl
    have whichGCS : (acc.acctype == AccessType.AccessType_GCS) = false := by rw [data]; rfl
    have gcsRun : HaveGCS () s2 = .ok (featureAt s2.regs .FEAT_GCS) s2 := by rw [HaveGCS,
        feature_run]
    simp only [which, whichDC, whichIC, whichGCS, overlay, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ite_false, nr, nw, noTags]
    refine Runs.bind (Runs.bind ⟨_, s2, gcsRun, Runs.pure ?_⟩)
    refine Runs.pure ⟨frame, ?_⟩
    have afetch : a.fetch = false := which
    by_cases r : (acc.read && !expected.r) = true <;>
      by_cases wrt : (acc.write && !expected.w) = true <;>
      simp [permissionResult, a, accessOf, which, expected, r, wrt, hyp.zero.2.2.1]
  · have which : (acc.acctype == AccessType.AccessType_IFETCH) = true := by rw [fetch]; rfl
    have afetch : a.fetch = true := which
    simp only [which, overlay, Bool.false_and, Bool.false_eq_true, ite_true, ite_false, nx,
        isDevice]
    refine Runs.bind (Runs.ite ?_ ?_)
    · intro dev
      refine Runs.frameOk instrDevice_check fun b v f => ?_
      exact Runs.pure ⟨frame.trans f, fetchPermissionResult c a d tab fault b afetch (fun _ => dev)⟩
    · intro _
      exact Runs.pure (Runs.pure ⟨frame, fetchPermissionResult c a d tab fault false afetch (fun h
          => Bool.noConfusion h)⟩)
  · have which : (acc.acctype == AccessType.AccessType_IFETCH) = false := by rw [data]; rfl
    have whichDC : (acc.acctype == AccessType.AccessType_DC) = false := by rw [data]; rfl
    have whichIC : (acc.acctype == AccessType.AccessType_IC) = false := by rw [data]; rfl
    have whichGCS : (acc.acctype == AccessType.AccessType_GCS) = false := by rw [data]; rfl
    have gcsRun : HaveGCS () s2 = .ok (featureAt s2.regs .FEAT_GCS) s2 := by rw [HaveGCS,
        feature_run]
    simp only [which, whichDC, whichIC, whichGCS, overlay, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ite_false, nr, nw, noTags]
    refine Runs.bind (Runs.bind ⟨_, s2, gcsRun, Runs.pure ?_⟩)
    refine Runs.pure ⟨frame, ?_⟩
    have afetch : a.fetch = false := which
    by_cases r : (acc.read && !expected.r) = true <;>
      by_cases wrt : (acc.write && !expected.w) = true <;>
      simp [permissionResult, a, accessOf, which, expected, r, wrt, hyp.zero.2.2.1]
  · have which : (acc.acctype == AccessType.AccessType_IFETCH) = false := by rw [data]; rfl
    have whichDC : (acc.acctype == AccessType.AccessType_DC) = false := by rw [data]; rfl
    have whichIC : (acc.acctype == AccessType.AccessType_IC) = false := by rw [data]; rfl
    have whichGCS : (acc.acctype == AccessType.AccessType_GCS) = false := by rw [data]; rfl
    have gcsRun : HaveGCS () s2 = .ok (featureAt s2.regs .FEAT_GCS) s2 := by rw [HaveGCS,
        feature_run]
    simp only [which, whichDC, whichIC, whichGCS, overlay, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ite_false, nr, nw, noTags]
    refine Runs.bind (Runs.bind ⟨_, s2, gcsRun, Runs.pure ?_⟩)
    refine Runs.pure ⟨frame, ?_⟩
    have afetch : a.fetch = false := which
    by_cases r : (acc.read && !expected.r) = true <;>
      by_cases wrt : (acc.write && !expected.w) = true <;>
      simp [permissionResult, a, accessOf, which, expected, r, wrt, hyp.zero.2.2.1]

theorem alignment_okV2 {s s0 : State} {va : BitVec 64} {c : Cfg} {w : S1TTWParams}
    {acc : AccessDescriptor} (scope : InScopeV2NF s va acc c) (aligned : Bool)
    (d : BitVec 64) (m : MemoryAttributes)
    (attrs : let a := c.attrs (accessOf acc aligned) d.toNat
             maRel a.mairByte (BitVec.ofNat 2 a.sh) m) :
    let a := accessOf acc aligned
    RegsVal (AArch64_S1HasAlignmentFault acc aligned w.ntlsmd m) s0
      (!a.fetch && (c.attrs a d.toNat).device && !a.aligned) := by
  dsimp only
  intro t _
  have dev := maRel_device attrs
  rcases scope.kind with kind | kind | kind | kind
  · have fetch : (acc.acctype == AccessType.AccessType_IFETCH) = false := by rw [kind]; rfl
    have zero : (acc.acctype == AccessType.AccessType_DCZero) = false := by rw [kind]; rfl
    obtain ⟨_, _, noTag, noLdSm⟩ := scope.plain
    simp [AArch64_S1HasAlignmentFault, fetch, zero, noTag, noLdSm,
      HaveMTEExt, bind, EStateM.bind, pure, EStateM.pure, accessOf, dev, Attrs.device]
  · have fetch : (acc.acctype == AccessType.AccessType_IFETCH) = true := by rw [kind]; rfl
    simp [AArch64_S1HasAlignmentFault, fetch, accessOf]
    rfl
  · have fetch : (acc.acctype == AccessType.AccessType_IFETCH) = false := by rw [kind]; rfl
    have zero : (acc.acctype == AccessType.AccessType_DCZero) = false := by rw [kind]; rfl
    obtain ⟨_, _, noTag, noLdSm⟩ := scope.plain
    simp [AArch64_S1HasAlignmentFault, fetch, zero, noTag, noLdSm,
      HaveMTEExt, bind, EStateM.bind, pure, EStateM.pure, accessOf, dev, Attrs.device]
  · have fetch : (acc.acctype == AccessType.AccessType_IFETCH) = false := by rw [kind]; rfl
    have zero : (acc.acctype == AccessType.AccessType_DCZero) = false := by rw [kind]; rfl
    obtain ⟨_, _, noTag, noLdSm⟩ := scope.plain
    simp [AArch64_S1HasAlignmentFault, fetch, zero, noTag, noLdSm,
      HaveMTEExt, bind, EStateM.bind, pure, EStateM.pure, accessOf, dev, Attrs.device]

theorem descriptorFlags_okV2 {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams}
    (hyp : L4Hyp s s0 va c wp0 w) {acc : AccessDescriptor} (scope : InScopeV2NF s va acc c)
    (f : FaultRecord) (descriptor : BitVec 128) :
    RegsRuns (descriptorFlags w acc f descriptor) s0 (descriptorFlagsRel c acc f
        (descriptor.setWidth 64)) := by
  have proj := hyp.proj
  simp only [wpProj, Prod.mk.injEq] at proj
  obtain ⟨_, _, _, _, _, _, ha, hd, _⟩ := proj
  have ha' : (w.ha == 1#1) = c.ha := by rw [ha, hyp.facts.ha]
  have hd' : (w.hd == 1#1) = c.hd := by rw [hd, hyp.facts.hd]
  have kind : (acc.acctype == AccessType.AccessType_AT ||
      (acc.acctype == AccessType.AccessType_IC || acc.acctype ==
          AccessType.AccessType_DC)) = false := by
    rcases scope.kind with hc | hc | hc | hc <;> rw [hc] <;> rfl
  have dbBit :
      (BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access descriptor 51]) == 1#1) =
        (descriptor.setWidth 64).toNat.testBit 51 := by
    rw [access128 descriptor 51 (by decide), BitVec.testBit_toNat, BitVec.getLsbD_setWidth]
    cases descriptor.getLsbD 51 <;> rfl
  intro st hst
  change Runs _ st (fun flags t => Frame st t ∧ descriptorFlagsRel _ _ _ _ flags)
  unfold descriptorFlags
  rw [ha', hd', hyp.zero.2.2.1, dbBit, kind]
  simp only [BitVec.reduceBEq, Bool.false_or, Bool.not_false, Bool.and_true]
  rw [iteBind]
  refine Runs.bind (Runs.mono (P := fun flag t => Frame st t ∧ ∃ af, afAllowed f af ∧ flag = (c.ha
      && af)) ?_ ?_)
  · by_cases haSet : c.ha = true
    · simp only [haSet, ite_true, Bool.true_and]
      exact Runs.regsRuns (afAllowed_ok f s0) hst fun flag t frame h => ⟨frame, flag, h, rfl⟩
    · have ha0 : c.ha = false := Bool.eq_false_iff.mpr haSet
      simp only [ha0, Bool.false_eq_true, ite_false, Bool.false_and]
      exact Runs.pure ⟨Frame.refl st, _, afDefault f, rfl⟩
  · intro flag t h
    obtain ⟨front, af, afOK, eq⟩ := h
    refine Runs.bind (Runs.regsRuns (dbAllowed_ok f s0) (front.1.trans
        hst) fun db u frame dbOK => ?_)
    refine Runs.pure ⟨front.trans frame, af, db, afOK, dbOK, eq, ?_⟩
    unfold Cfg.dbmWritable
    ac_rfl

open IsaWitness.Std.Translate.IgpCongr

theorem InScopeV2NF.igp {s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} (I : InScopeV2NF s va acc c)
    (g : Bool) : InScopeV2NF (igp g s) va acc c where
  cfg := (Proof.cfgAt_igp g s va).trans I.cfg
  el0 := I.el0
  nonsecure := I.nonsecure
  kind := I.kind
  plain := I.plain
  s1on := (runVal_igp' (IgpKeepAuto.ArmFull.Functions.AArch64_S1Enabled _ _) g s).trans I.s1on
  execEL0 := I.execEL0
  aarch64 := I.aarch64
  aa64el0 := I.aa64el0
  noA32 := I.noA32
  curSS := (runVal_igp' (IgpKeepAuto.ArmFull.Functions.CurrentSecurityState _) g s).trans I.curSS
  noSPE := I.noSPE
  debugQuiet := let ⟨⟨g', h1, h2⟩, h3⟩ := I.debugQuiet
    ⟨⟨g', (runVal_igp' (IgpKeepAuto.ArmFull.Functions.AArch64_GenerateDebugExceptions
        _) g s).trans h1, h2⟩,
      (runVal_igp' (IgpKeepAuto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint _) g s).trans h3⟩
  descMem := I.descMem

theorem InScopeV2NF.regsAt {s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} (I : InScopeV2NF s va acc c)
    (d : BitVec 64) : InScopeV2NF (regsAt acc d s) va acc c := by
  unfold Proof.regsAt; split
  · exact I.igp _
  · exact I

open IsaWitness.Std.Translate.Loop.StageLoopBodies
variable {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams}

theorem walk_presentV2 {acc : AccessDescriptor} (I : InScopeV2NF s va acc c)
    (hpre : (c.epd || c.vaOutOfRange (accessOf acc
        true) va || c.e0pd) = false) (t : State) (hm : t.mem = s.mem) :
    ∀ a ∈ (c.walkFrom (memOf t) va 4 c.startLevel c.tableBase0 {}).1, DescPresent t a := by
  intro a ha
  have hmo : memOf t = memOf s := by unfold memOf; rw [hm]
  rw [hmo] at ha
  have hr : (translate c (memOf s) (accessOf acc true) va).reads =
      (c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {}).1 := by
    unfold translate; rw [hpre]; simp only [Bool.false_eq_true, ite_false]
    split <;> rfl
  have hd := I.descMem a (hr ▸ ha)
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · have := (hd 0 (by omega)).2.1; simpa using this
  · have := (hd 0 (by omega)).2.2; simpa using this
  · have := (hd i hi).1; rw [hm]; exact Option.isSome_iff_exists.mp this

private theorem s1loopV2 (H : L4Hyp s s0 va c wp0 w) {acc : AccessDescriptor} (I : InScopeV2NF s va acc c)
    (hk : TranslateKind acc.acctype) (aligned : Bool)
    (hpre : (c.epd || c.vaOutOfRange (accessOf acc true) va || c.e0pd) = false)
    (da : AccessDescriptor) (dip : AddressDescriptor) (desc : BitVec 128) (f : FaultRecord) (md nd :
        BitVec 128)
    (b1 b2 : Bool) (ws : TTWState) (hf : f.statuscode = Fault.Fault_None)
    (t : State) (ht : t.regs = s0.regs) (hm : t.mem = s.mem)
    {Pok : AccessDescriptor × AddressDescriptor × BitVec 128 ×
        FaultRecord × BitVec 128 × BitVec 128 × Bool × Bool ×
      TTWState → State → Prop} {Pth : FaultRecord × AddressDescriptor → State → Prop}
    (Kerr : ∀ (k : FaultKind) (l : Nat) (t' : State) (evs : List Event) (ad : AddressDescriptor),
      (c.walkFrom (memOf
          t) va 4 c.startLevel c.tableBase0 {}).2 = .error (k, l) → FrameEv t t' evs →
      ReadsLog (c.walkFrom (memOf t) va 4 c.startLevel c.tableBase0 {}).1 evs →
      Pth ({ f with statuscode := faultCode k, level := (l : Int) }, ad) t')
    (hTTE : ∀ {s' s0' : State}, L4Hyp s' s0' va c wp0 w → RegsFrameOk (CreateAccDescTTEUpdate
        acc) s0')
    (Kok : ∀ x u, LeafOut H acc aligned f t x u → Pok x u) :
    RunsE (ArmFull.sailUntilFuelM 1048576 s1_loop0_condition (da, dip, desc, f, md, nd, b1, b2, ws)
      (s1_loop0_body c.regime va aligned acc w (w.txsz.toNat : Int) (w.txsz.toNat :
          Int))) t Pok Pth := by
  have hepd : c.epd = false := by simp only [Bool.or_eq_false_iff] at hpre; exact hpre.1.1
  have hd128 : (w.d128 == 1#1) = false := by rw [H.zero.1]; decide
  refine RunsE.untilStep 1048575 ?_
  simp only [s1_loop0_body, Int.lt_irrefl, gt_iff_lt, decide_false, Bool.false_eq_true, ite_false,
      hd128]
  have hdcic : acc.acctype ≠ AccessType.AccessType_DC ∧ acc.acctype ≠ AccessType.AccessType_IC := by
    rcases hk with h | h | h | h <;> rw [h] <;> constructor <;> intro h <;> cases h
  have W := s1walk_runs c w c.regime acc va s0 t (envOf H) permRel
    (fun p tp d p' h hp => permRel_step p p' tp d h hp)
    (mkS1Env H maRel _ (opRel c) (opOk H) acc I.nonsecure ⟨_, by
      simp only [Bool.or_eq_false_iff] at hpre; exact hpre.1.2⟩)
    ht I.nonsecure hdcic hepd (startLevel_le c) f hf (walk_presentV2 I hpre t hm)
  refine RunsE.bind (RunsE.bind (RunsE.mono (RunsE.lift W) (fun r t1 hr => RunsE.pure ?_) (fun _ _ h
      => h)))
  obtain ⟨evs, hfr, hlog, hwo⟩ := hr
  revert hwo
  cases hw : (c.walkFrom (memOf t) va 4 c.startLevel c.tableBase0 {}).2 with
  | error kl =>
    obtain ⟨k, l⟩ := kl
    intro hwo
    simp only [WalkOut] at hwo
    dsimp only
    have hne : (r.1.statuscode != Fault.Fault_None) = true := by
      rw [hwo]; cases k <;> rfl
    simp only [hne, ite_true]
    refine RunsE.bind (RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun ad t2 g2 => RunsE.throw ?_))
    rw [hwo]
    exact Kerr k l t2 evs ad hw (by simpa using hfr.trans g2.ev) hlog
  | ok x =>
    obtain ⟨lvl, a, d, tp⟩ := x
    intro hwo
    simp only [WalkOut] at hwo
    obtain ⟨hr1, hra, hrd, hleaf, p, hpr, hop⟩ := hwo
    obtain ⟨da1, ad1, ws1, d1⟩ := r
    simp only at hr1 hra hrd hleaf hop
    subst hrd
    dsimp only
    have hn : (({ f with level := (lvl : Int) } :
        FaultRecord).statuscode != Fault.Fault_None) = false := by
      show (f.statuscode != Fault.Fault_None) = false
      rw [hf]; rfl
    rw [hr1]
    simp only [hn, Bool.false_eq_true, ite_false]
    have hg : (ws1.guardedpage ==
        1#1) = d1.getLsbD 50 := by rw [hleaf.gp]; cases d1.getLsbD 50 <;> rfl
    rw [hg]
    refine guard_step (d1.getLsbD 50) rfl ?_
    have hfr' : FrameEv (regsAt acc d1 t) (regsAt acc d1 t1) evs := hfr.regsAt acc d1
    have hs1 : (regsAt acc d1 t1).regs = (regsAt acc d1 s0).regs := regsAt_regs (by rw [hfr.1, ht])
    have hreg : (regsAt acc d1 t).regs = (regsAt acc d1 s0).regs := regsAt_regs ht
    have hmb : (regsAt acc d1 t).mem = t.mem := regsAt_mem acc d1 t
    have H' := H.regsAt acc d1
    have I' := I.regsAt d1
    have hTTE' := hTTE H'
    change RunsE _ (regsAt acc d1 t1) _ _
    generalize regsAt acc d1 s0 = S0 at hs1 hreg H' hTTE'
    generalize regsAt acc d1 t1 = t1 at hs1 hfr' ⊢
    clear hfr
    have hma := leaf_maRel H acc aligned d1 ws1.memattrs hleaf.memattrs
    refine RunsE.bind (RunsE.bind (RunsE.lift (Runs.regsVal (alignment_okV2 (w :=
        w) I' aligned d1 ws1.memattrs hma) hs1 ?_)))
    generalize hfa : (if (!(accessOf acc aligned).fetch && (c.attrs (accessOf acc
        aligned) d1.toNat).device &&
        !(accessOf acc aligned).aligned) = true then
        ({ f with statuscode := Fault.Fault_Alignment, level := (lvl : Int) } : FaultRecord)
      else ({ f with level := (lvl : Int) } : FaultRecord)) = fa
    refine RunsE.bind (RunsE.mono (P := fun f2 t2 => Frame t1 t2 ∧
        ((fa.statuscode == Fault.Fault_None) = true → permissionResult c (accessOf acc
            aligned) d1 tp fa f2) ∧
        ((fa.statuscode == Fault.Fault_None) = false → f2 = fa))
      (RunsE.ite (fun hok => RunsE.lift (Runs.regsRuns
        (checkPerms_okV2 H' acc I' aligned fa ws1 p d1 tp hpr hop hma) hs1 fun f2 t2 g2 hp2 =>
          ⟨g2, fun _ => hp2, fun h => by simp_all⟩))
        (fun hnok => RunsE.pure ⟨Frame.refl t1, fun h => absurd h hnok, fun _ => rfl⟩))
      (fun f2 t2 hq => ?_) (fun _ _ h => h))
    obtain ⟨g2, hperm, hnperm⟩ := hq
    have hs2 : t2.regs = S0.regs := by rw [g2.1, hs1]
    generalize hD : BitVec.updateSubrange (BitVec.updateSubrange desc 63 0 d1) 127 64 Zeros = D
    have hha : (w.ha == 1#1) = c.ha := by rw [H.fields.2.2.2]
    rw [hha]
    refine RunsE.bind (RunsE.mono (P := fun af t3 => Frame t2 t3 ∧ ∃ afv, afAllowed f2 afv ∧ af =
        (c.ha && afv))
      (RunsE.ite (fun hh => RunsE.lift (Runs.regsRuns (afAllowed_ok f2 S0) hs2 fun af t3 g3 h3 =>
          ⟨g3, af, h3, by simp [hh]⟩))
        (fun hh => RunsE.pure ⟨Frame.refl t2, f2.statuscode == Fault.Fault_None, ?afF, by
            simp_all⟩))
      (fun af t3 hq3 => ?_) (fun _ _ h => h))
    case afF =>
      simp only [afAllowed]; split <;> simp_all <;> split <;> simp_all
    obtain ⟨g3, afv, haf, hafe⟩ := hq3
    have hs3 : t3.regs = S0.regs := by rw [g3.1, hs2]
    refine RunsE.bind (RunsE.bind (RunsE.lift (Runs.regsRuns (dbAllowed_ok f2
        S0) hs3 fun dbv t4 g4 hdbA => ?_)))
    have hs4 : t4.regs = S0.regs := by rw [g4.1, hs3]
    have kind : (acc.acctype == AccessType.AccessType_AT ||
        (acc.acctype == AccessType.AccessType_IC || acc.acctype ==
            AccessType.AccessType_DC)) = false := by
      rcases hk with h | h | h | h <;> rw [h] <;> rfl
    have hhd : (w.hd == 1#1) = c.hd := by
      have proj := H.proj
      simp only [wpProj, Prod.mk.injEq] at proj
      rw [proj.2.2.2.2.2.2.2.1, H.facts.hd]
    simp only [pure_bind, kind, hhd, H.zero.2.2.1, BitVec.reduceBEq, Bool.false_or, Bool.not_false,
        Bool.and_true]
    refine RunsE.pure ?_
    generalize hdbv : (dbv && c.ha && c.hd && BitVec.setWidth 1 (BitVec.join1 [BitVec.access D
        51]) == 1#1 &&
      acc.write) = db
    have happ : ∀ x y : Bool, (if y = true then Sail.BitVec.update (if x = true then
        Sail.BitVec.update D 10 (Bit 1#1)
        else D) 7 (Bit 0#1) else if x = true then Sail.BitVec.update D 10 (Bit 1#1) else D) =
        applyDescriptorFlags D x y := by
      intro x y; cases x <;> cases y <;> rfl
    simp only [happ]
    by_cases hch : applyDescriptorFlags D af db = D
    · simp only [hch, bne_self_eq_false, Bool.false_eq_true, ite_false, pure_bind]
      refine RunsE.pure (RunsE.pure ?_)
      unfold s1_loop0_condition
      refine RunsE.pure ?_
      simp only [beq_self_eq_true, Bool.true_or, ite_true]
      have hlow : D.setWidth 64 = d1 := by rw [← hD, slot_low]
      have hnone : leafUpdate a d1 af db = none := by
        have h := descriptorFlags_update a D af db
        simp only [hch, ite_true, hlow] at h
        exact h
      subst hfa
      refine Kok _ _ ⟨lvl, a, d1, tp, p, f2, af, db, evs, [], hw, hlog, hleaf, hpr, rfl,
        ⟨fun h => hperm h, fun h => hnperm h⟩, ⟨afv, dbv, haf, hdbA, hafe, ?_⟩, ?_, ?_⟩
      · rw [← hdbv, slot_bit51, hlow]
        unfold Cfg.dbmWritable
        ac_rfl
      · rw [hnone]
        exact (hfr'.trans (g2.trans (g3.trans g4)).ev).upd_none
      · rw [hnone]; rfl
    · have hne : (applyDescriptorFlags D af db != D) = true := by simp [hch]
      simp only [hne, ite_true]
      refine RunsE.bind (RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ 1619) fun l t5 g5 =>
        RunsE.liftFrame (FrameOk.undefAD l) fun _ t6 g6 => ?_)))
      have hs6 : t6.regs = S0.regs := by rw [g6.1, g5.1, hs4]
      refine RunsE.bind (RunsE.lift (Runs.regsFrameOk hTTE' hs6 fun tte t7 g7 => ?_))
      have hs7 : t7.regs = S0.regs := by rw [g7.1, hs6]
      refine RunsE.bind (RunsE.mono (P := fun b u => Frame t7 u ∧ b = false)
        (RunsE.ite (fun hr => RunsE.lift (Runs.regsRuns ((envOf H').el2 (by simpa using hr)) hs7
            fun b u gu hb => ⟨gu, hb⟩))
          (fun _ => RunsE.pure ⟨Frame.refl t7, rfl⟩))
        (fun b t8 hb8 => ?_) (fun _ _ h => h))
      obtain ⟨g8, rfl⟩ := hb8
      simp only [Bool.false_eq_true, ite_false, pure_bind]
      have hlow : D.setWidth 64 = d1 := by rw [← hD, slot_low]
      have hupd : leafUpdate a d1 af db = some ⟨a, d1, updVal d1 af db⟩ := by
        have h := descriptorFlags_update a D af db
        simp only [hch, ite_false, descriptorFlags_low, hlow] at h
        exact h
      have hlow' : D = d1.setWidth 128 := by rw [← hD, slot_def]
      have hX : applyDescriptorFlags D af db = (updVal d1 af db).setWidth 128 := by rw [hlow',
          apply_setWidth]
      have hF8 : FrameEv (regsAt acc d1 t) t8 evs := by
        have := hfr'.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans (g7.trans g8)))))).ev
        simpa using this
      have hs8 : t8.regs = S0.regs := hF8.1.trans hreg
      have hmo : memOf t8 = memOf t := by unfold memOf; rw [hF8.2.1, hmb]
      obtain ⟨hmem, hrd⟩ := walkFrom_leaf_read c (memOf
          t) va 4 c.startLevel c.tableBase0 {} lvl a d1 tp hw
      have hpres : DescPresent t8 ad1.paddress.address.toNat := by
        have := walk_presentV2 I hpre t hm a hmem
        unfold DescPresent at this ⊢; rw [hF8.2.1, hmb, hra]; exact this
      have hexp : readDesc (memOf t8) (w.ee ==
          1#1) ad1.paddress.address.toNat = Sail.BitVec.extractLsb D 63 0 := by
        rw [hmo, hra, ← H.fields.2.2.1, ← hrd, hlow', extract_low]
      rw [hX]
      refine RunsE.bind (RunsE.bind (RunsE.lift (Runs.mono (memSwap_ok w.ee _ _ tte ad1 _ f2 t8
        (fun u hu => (envOf H').rme u (hu.trans hs8)) hpres hexp) fun r t9 hr9 => ?_)))
      obtain ⟨rfl, rd, wr, hrd9, hwr9, hreg9, hmem9, hev9, hc9, hcy9, ho9, htg9⟩ := hr9
      refine RunsE.pure (RunsE.pure (RunsE.pure (RunsE.pure ?_)))
      unfold s1_loop0_condition
      refine RunsE.pure ?_
      simp only [extract_low, slot_def, beq_self_eq_true, Bool.or_true, ite_true]
      subst hfa
      refine Kok _ _ ⟨lvl, a, d1, tp, p, f2, af, db, evs, [rd, wr], hw, hlog, hleaf, hpr, rfl,
        ⟨fun h => hperm h, fun h => hnperm h⟩, ⟨afv, dbv, haf, hdbA, hafe, ?_⟩, ?_, ?_⟩
      · rw [← hdbv, slot_bit51, hlow]
        unfold Cfg.dbmWritable
        ac_rfl
      · rw [hupd]
        refine hF8.then_upd ⟨hreg9, ?_, hev9, hc9, hcy9, ho9, htg9⟩
        rw [hmem9, hra, ← H.fields.2.2.1, hlow', extract_low, extract_low]
      · rw [hupd]
        obtain ⟨v1, k1, rfl⟩ := hrd9
        obtain ⟨v2, k2, x2, y2, rfl⟩ := hwr9
        simp [memAccesses, hra]

theorem leaf_altV2 (c : Cfg) (m : PhysMem) (acc : AccessDescriptor)
    (hk : TranslateKind acc.acctype)
    (aligned : Bool) (va : BitVec 64) (f : FaultRecord) (hf : f.statuscode = Fault.Fault_None)
    (hpre : (c.epd || c.vaOutOfRange (accessOf acc aligned) va || c.e0pd) = false)
    (lvl a : Nat) (d : BitVec 64) (tp : TablePerms)
    (hw : (c.walkFrom m va 4 c.startLevel c.tableBase0 {}).2 = .ok (lvl, a, d, tp))
    (f2 : FaultRecord) (af db : Bool)
    (hfault : let fa : FaultRecord := if alignFault c acc aligned d = true then
        { f with statuscode := Fault.Fault_Alignment, level := (lvl : Int) } else
            { f with level := (lvl : Int) }
      ((fa.statuscode == Fault.Fault_None) = true → permissionResult c (accessOf acc
          aligned) d tp fa f2) ∧
      ((fa.statuscode == Fault.Fault_None) = false → f2 = fa))
    (hflags : descriptorFlagsRel c acc f2 d (af, db)) :
    let R := translate c m (accessOf acc aligned) va
    R.reads = (c.walkFrom m va 4 c.startLevel c.tableBase0 {}).1 ∧ R.leaf = some (lvl, a, d, tp) ∧
    ∃ alt ∈ R.alts, alt.update = leafUpdate a d af db ∧
      match alt.outcome with
      | .ok pa ats nG gp => f2.statuscode = Fault.Fault_None ∧
          pa = c.outputAddr lvl (c.leafBase lvl d.toNat) d.toNat va ∧ ats = c.attrs (accessOf acc
              aligned) d.toNat ∧
          nG = d.getLsbD 11 ∧ gp = d.getLsbD 50
      | .fault k l => f2.statuscode = k.code ∧ f2.level = (l : Int) ∧ f2.access = f.access := by
  intro R
  have alts := descriptorFlags_alts hflags a
  simp only at alts
  obtain ⟨altNone, altAlign, altPerm⟩ := alts
  generalize hW : c.walkFrom m va 4 c.startLevel c.tableBase0 {} = W at hw
  obtain ⟨rs, wr⟩ := W
  simp only at hw
  subst hw
  simp only [R, translate, hpre, hW, Bool.false_eq_true, ite_false]
  refine ⟨by trivial, by trivial, ?_⟩
  have tb10 : d.toNat.testBit 10 = d.getLsbD 10 := by rw [BitVec.testBit_toNat]
  have hwr : (accessOf acc aligned).write = acc.write := rfl
  obtain hgpr | hif : (acc.acctype == AccessType.AccessType_IFETCH) = false ∨
      acc.acctype = AccessType.AccessType_IFETCH := by
    rcases hk with h | h | h | h
    · exact .inl (by rw [h]; rfl)
    · exact .inr h
    · exact .inl (by rw [h]; rfl)
    · exact .inl (by rw [h]; rfl)
  rotate_left
  · -- instruction fetch: no alignment fault; execute permission, and Device execute is a choice
    have hfetch : (accessOf acc aligned).fetch = true := by simp only [accessOf, hif]; rfl
    simp only [alignFault, hfetch, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false,
        Bool.true_and]
      at hfault ⊢
    have hp := hfault.1 (by show (f.statuscode == Fault.Fault_None) = true; rw [hf]; rfl)
    simp only [permissionResult, hfetch, ite_true, Bool.true_and] at hp
    obtain ⟨hlv, hac, -, -, hres⟩ := hp
    by_cases hx : (c.el0Perms tp d.toNat).x = true
    · simp only [hx, Bool.not_true, Bool.false_eq_true, ite_false, Bool.and_true] at hres ⊢
      by_cases hdev : (c.attrs (accessOf acc aligned) d.toNat).device = true
      · simp only [hdev, ite_true] at hres ⊢
        rcases hres with hres | hres
        · have hs2 : f2.statuscode = Fault.Fault_None := by rw [hres]; exact hf
          refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), (altNone
              hs2).symm, hs2, rfl, rfl, ?_, ?_⟩
          · rw [BitVec.testBit_toNat]
          · rw [BitVec.testBit_toNat]
        · obtain ⟨af', haf', heq⟩ := altPerm hres
          refine ⟨⟨.fault .permission lvl, leafUpdate a d af'
              false⟩, List.mem_append_left _ ?_, heq.symm, hres,
            hlv, hac⟩
          simp only [List.mem_flatMap, List.mem_map]
          refine ⟨af', ?_, false, ?_, rfl⟩
          · cases af' <;> simp only [tb10] <;> split <;> simp_all
          · simp
      · simp only [hdev, Bool.false_eq_true, ite_false] at hres ⊢
        have hs2 : f2.statuscode = Fault.Fault_None := by rw [hres]; exact hf
        refine ⟨_, List.mem_singleton_self _, (altNone hs2).symm, hs2, rfl, rfl, ?_, ?_⟩
        · rw [BitVec.testBit_toNat]
        · rw [BitVec.testBit_toNat]
    · have hx' : (c.el0Perms tp d.toNat).x = false := Bool.eq_false_iff.mpr hx
      simp only [hx', Bool.not_false, ite_true, Bool.and_false, Bool.false_eq_true,
          ite_false] at hres ⊢
      obtain ⟨af', haf', heq⟩ := altPerm hres
      refine ⟨⟨.fault .permission lvl, leafUpdate a d af' false⟩, ?_, heq.symm, hres, hlv, hac⟩
      simp only [List.mem_flatMap, List.mem_map]
      refine ⟨af', ?_, false, ?_, rfl⟩
      · cases af' <;> simp only [tb10] <;> split <;> simp_all
      · simp
  have hfetch : (accessOf acc aligned).fetch = false := hgpr
  simp only [alignFault, hfetch, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_eq_true,
      ite_false]
    at hfault ⊢
  by_cases hal : ((c.attrs (accessOf acc
      aligned) d.toNat).device && !(accessOf acc aligned).aligned) = true
  · simp only [hal, ite_true] at hfault ⊢
    have hf2 := hfault.2 rfl
    have hs2 : f2.statuscode = Fault.Fault_Alignment := by rw [hf2]
    obtain ⟨af', db', haf', hdb', heq⟩ := altAlign hs2
    refine ⟨⟨.fault .alignment lvl, leafUpdate a d af' db'⟩, ?_, heq.symm, ?_, ?_, ?_⟩
    · simp only [List.mem_flatMap, List.mem_map]
      refine ⟨af', ?_, db', ?_, rfl⟩
      · cases af' <;> simp only [tb10] <;> split <;> simp_all
      · cases db' <;> split <;> simp_all
    · exact hs2
    · rw [hf2]
    · rw [hf2]
  · simp only [hal, Bool.false_eq_true, ite_false] at hfault ⊢
    have hp := hfault.1 (by show (f.statuscode == Fault.Fault_None) = true; rw [hf]; rfl)
    simp only [permissionResult, hfetch, Bool.false_eq_true, ite_false, Bool.false_and] at hp
    obtain ⟨hlv, hac, -, -, hres⟩ := hp
    by_cases hden : ((accessOf acc aligned).read && !(c.el0Perms tp d.toNat).r ||
        (accessOf acc aligned).write && !(c.el0Perms tp d.toNat).w) = true
    · simp only [hden, ite_true] at hres ⊢
      obtain ⟨af', haf', heq⟩ := altPerm hres
      refine ⟨⟨.fault .permission lvl, leafUpdate a d af' false⟩, ?_, heq.symm, hres, hlv, hac⟩
      simp only [List.mem_flatMap, List.mem_map]
      refine ⟨af', ?_, false, ?_, rfl⟩
      · cases af' <;> simp only [tb10] <;> split <;> simp_all
      · simp
    · simp only [hden, Bool.false_eq_true, ite_false] at hres ⊢
      have hs2 : f2.statuscode = Fault.Fault_None := by rw [hres]; exact hf
      refine ⟨_, List.mem_singleton_self _, (altNone hs2).symm, hs2, rfl, rfl, ?_, ?_⟩
      · rw [BitVec.testBit_toNat]
      · rw [BitVec.testBit_toNat]

/-- `StS1Tail` over the V2 scope (decision 274). -/
def StS1TailClass : Prop :=
  ∀ {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams},
    L4Hyp s s0 va c wp0 w →
    ∀ (acc : AccessDescriptor), InScopeV2NF s va acc c →
    ∀ (aligned : Bool) (L : Nat) (d : BitVec 64) (ws : TTWState)
      (da : AccessDescriptor) (ipa : AddressDescriptor) (descriptor : BitVec 128)
      (f : FaultRecord) (memDesc newDesc : BitVec 128) (a64 aligned2 : Bool),
    (f.statuscode = Fault.Fault_None →
      (L = 3 ∨ c.blockOK L = true) ∧ ws.level = (L : Int) ∧
      ws.baseaddress.address.toNat = c.leafBase L d.toNat ∧ ws.baseaddress.paspace =
          PASpace.PAS_NonSecure ∧
      (ws.contiguous == 1#1) = c.contiguous L d.toNat ∧
      (let attrs := c.attrs (accessOf acc aligned) d.toNat
       maRel attrs.mairByte (BitVec.ofNat 2 attrs.sh) ws.memattrs)) →
    ∀ t : State, t.regs = s0.regs →
    RunsE (IsaWitness.Std.Translate.Loop.StageLoopBodies.s1Tail c.regime va acc w
        (da, ipa, descriptor, f, memDesc, newDesc, a64, aligned2, ws)) t
      (fun result u => Frame t u ∧ result.1 = f ∧
        (f.statuscode = Fault.Fault_None →
          Agrees s va acc c
            (.ok (c.outputAddr L (c.leafBase L d.toNat) d.toNat va)
              (c.attrs (accessOf acc aligned) d.toNat) (d.getLsbD 11) (d.getLsbD 50)) result.2 ∧
          ((c.attrs (accessOf acc aligned) d.toNat).forceNC = false →
            Proof.classRel (c.attrs (accessOf acc aligned) d.toNat).mairByte result.2.memattrs)))
      (fun _ _ => False)

theorem s1Tail_class : StS1TailClass := by
  intro s s0 va c wp0 w H acc scope aligned L d ws da ipa descriptor f memDesc newDesc a64 aligned2
      leaf t ht
  let a := accessOf acc aligned
  let attrs := c.attrs a d.toNat
  have tlb : ArmFull.readReg Register.__tlb_enabled t = .ok false t := by
    have localOff : Register.__tlb_enabled.get t.regs = false := by
      rw [ht, ← H.regs]; exact H.facts.tlb
    change EStateM.Result.ok (Register.__tlb_enabled.get t.regs) t = _
    rw [localOff]
  unfold IsaWitness.Std.Translate.Loop.StageLoopBodies.s1Tail
  dsimp only
  refine RunsE.bind (RunsE.bind (RunsE.lift ⟨false, t, tlb, ?_⟩))
  refine RunsE.bind (RunsE.pure ?_)
  refine RunsE.pure ?_
  simp only [Bool.false_and, Bool.false_eq_true, ite_false, pure_bind]
  refine RunsE.ite ?_ ?_
  · intro bad
    refine RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun adr u frame => RunsE.pure ⟨frame, rfl, ?_⟩)
    intro clean
    rw [clean] at bad
    cases bad
  · intro clean
    have hf : f.statuscode = Fault.Fault_None := flaggedFault f |>.mp (Bool.eq_false_iff.mpr clean)
    obtain ⟨legal, level, base, space, contiguous, raw⟩ := leaf hf
    have useOA : RegsRuns (StageOA va w.d128 w.tgx ws) s0
        (fun pa => pa.address.toNat = c.outputAddr L (c.leafBase L d.toNat) d.toNat va ∧
          pa.paspace = PASpace.PAS_NonSecure) := by
      intro st hs
      have hoa := oa_ok s s0 va c wp0 w H L d ws legal level base contiguous
      obtain ⟨out, u, run, frame, outAddr⟩ := hoa st hs
      have runW : StageOA va w.d128 w.tgx ws st = .ok out u := by
        rwa [H.zero.1]
      exact ⟨out, u, runW, frame, outAddr, ((oaSpace va w ws) st out u runW).trans space⟩
    refine RunsE.bind (RunsE.lift (Runs.regsRuns useOA ht fun oa u fo ⟨address, pas⟩ => ?_))
    refine RunsE.bind (RunsE.bind (RunsE.liftFrame (by frame2_tac) fun _ _ fl => ?_))
    refine RunsE.liftFrame (by unfold undefined_MemoryAttributes; frame2_tac) fun _ v fm => ?_
    have start := fo.trans (fl.trans fm)
    have ht' := start.1.trans ht
    have ic := EvalTo.ofDetH (icache_det c.regime s0 H.facts.v1) H.facts.ic H.regs
    have dc := EvalTo.ofDetH (dcache_det c.regime s0 H.facts.v1) H.facts.dc H.regs
    have device : (ws.memattrs.memtype == MemType.MemType_Device) = attrs.device := maRel_device raw
    have normal : (ws.memattrs.memtype == MemType.MemType_Normal) = !attrs.device := by
      rw [normal_iff_not_device, device]
    have force := forceNC_cases c a d
    let fetchNC := a.fetch && (attrs.device || !c.icache)
    let dataNC := !a.fetch && !attrs.device && !c.dcache
    have forceSplit : attrs.forceNC = (fetchNC || dataNC) := force
    refine RunsE.bind (RunsE.mono (fetchNC_runs c.regime acc ws.memattrs v s0 ht' c.icache ic)
      (fun b m hm => ?_) (fun _ _ h => h))
    obtain ⟨ff, bf⟩ := hm
    have eqFetch : b = fetchNC := by rw [bf, device]; rfl
    refine RunsE.bind (RunsE.mono (P := fun m u => Frame v u ∧ cachePrepared attrs ws.memattrs m)
      ?_ ?_ (fun _ _ h => h))
    · apply RunsE.ite
      · intro fetch
        have forceOn : attrs.forceNC = true := by rw [forceSplit, ← eqFetch, fetch, Bool.true_or]
        refine RunsE.bind (RunsE.lift (Runs.mono (normalNC_run m) fun _ _ hn => ?_))
        refine RunsE.pure ⟨ff.trans hn.1, ?_⟩
        simp only [cachePrepared, forceOn, ite_true]
        exact ⟨True.intro, hn.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2.1, hn.2.2.2.2.2.2⟩
      · intro fetch
        refine RunsE.bind (RunsE.mono (dataNC_runs c.regime acc ws.memattrs m s0 (ff.1.trans
            ht') c.dcache dc)
          (fun bb n hn => ?_) (fun _ _ h => h))
        obtain ⟨fd, bd⟩ := hn
        have eqData : bb = dataNC := by
          rw [bd, normal]
          change ((!a.fetch && !c.dcache && !attrs.device)) = _
          unfold dataNC
          ac_rfl
        refine RunsE.ite ?_ ?_
        · intro data
          have forceOn : attrs.forceNC = true := by rw [forceSplit, ← eqData, data, Bool.or_true]
          refine RunsE.bind (RunsE.lift (Runs.mono (normalNC_run n) fun nc z hc => ?_))
          have fNC := ff.trans (fd.trans hc.1)
          refine RunsE.bind (RunsE.mono (tailTagChoice ws.memattrs z) (fun choice finish ft => ?_)
            (fun _ _ h => h))
          refine RunsE.pure ⟨fNC.trans ft, ?_⟩
          simp only [cachePrepared, forceOn, ite_true]
          cases choice <;>
            exact ⟨rfl, hc.2.1, by first | exact hc.2.2.2.1 | rfl, hc.2.2.2.2.1,
              hc.2.2.2.2.2.1, hc.2.2.2.2.2.2⟩
        · intro data
          have forceOff : attrs.forceNC = false := by
            rw [forceSplit, ← eqFetch, ← eqData, Bool.eq_false_iff.mpr fetch, Bool.eq_false_iff.mpr
                data]
            rfl
          exact RunsE.pure ⟨ff.trans fd, by simp [cachePrepared, forceOff]⟩
    · intro prepared u hp
      obtain ⟨preparedFrame, preparedOK⟩ := hp
      have stateFrame := start.trans preparedFrame
      refine RunsE.bind
        (RunsE.mono (tailEL2_off H _ u (stateFrame.1.trans ht)) (fun b z hb => ?_) (fun _ _ h => h))
      obtain ⟨el2Frame, eq⟩ := hb
      simp only [eq, Bool.false_eq_true, ite_false]
      have ls64 := scope.plain.2.1
      simp only [ls64, Bool.false_and, Bool.false_eq_true, ite_false]
      refine RunsE.bind (RunsE.pure ?_)
      let cooked := { prepared with shareability := EffectiveShareability prepared }
      refine RunsE.bind (RunsE.lift (Runs.mono (createAddress_run va oa cooked
          z) fun ad m had => ?_))
      obtain ⟨adFrame, adVA, adPA, adAttrs, adFault⟩ := had
      refine RunsE.bind (RunsE.lift ⟨DEFAULT_MECID, m, ?_, ?_⟩)
      · simpa only [adPA, pas] using outputMecid_nonSecure w c.regime va descriptor m
      · apply RunsE.pure
        refine ⟨stateFrame.trans (el2Frame.trans adFrame), rfl, fun _ => ?_⟩
        refine ⟨⟨adVA, adFault, ?_, ?_, ?_⟩, ?_⟩
        · simpa only [adPA] using address
        · simpa only [adPA] using pas
        · simpa only [adAttrs] using agreeAttrs H a d ws.memattrs cooked raw (cachePrepared_final
            preparedOK)
        · intro off
          have same : prepared = ws.memattrs := by
            change attrs.forceNC = false at off
            simpa only [cachePrepared, off, Bool.false_eq_true, ite_false] using preparedOK
          change Proof.classRel attrs.mairByte ad.memattrs
          rw [adAttrs]
          unfold cooked
          rw [same]
          exact raw.2.2.2

theorem s1loop_epdV2 (H : L4Hyp s s0 va c wp0 w) {acc : AccessDescriptor} (I : InScopeV2NF s va acc c)
    (hva : ∃ a, c.vaOutOfRange a va = false) (aligned : Bool) (hepd : c.epd = true)
    (da : AccessDescriptor) (dip : AddressDescriptor) (desc : BitVec 128) (f : FaultRecord) (md nd :
        BitVec 128)
    (b1 b2 : Bool) (ws : TTWState) (t : State) (ht : t.regs = s0.regs)
    {Pok : S1Tup → State → Prop} {Pth : FaultRecord × AddressDescriptor → State → Prop}
    (K : ∀ (ad : AddressDescriptor) (t' : State), Frame t t' →
      Pth ({ f with statuscode := Fault.Fault_Translation, level := 0 }, ad) t') :
    RunsE (ArmFull.sailUntilFuelM 1048576 Loop.StageLoopBodies.s1_loop0_condition (da, dip, desc, f,
        md, nd, b1, b2, ws)
      (Loop.StageLoopBodies.s1_loop0_body c.regime va aligned acc w (w.txsz.toNat :
          Int) (w.txsz.toNat : Int)))
      t Pok Pth := by
  have hd128 : (w.d128 == 1#1) = false := by rw [H.zero.1]; decide
  refine RunsE.untilStep 1048575 ?_
  simp only [Loop.StageLoopBodies.s1_loop0_body, Int.lt_irrefl, gt_iff_lt, decide_false,
      Bool.false_eq_true,
    ite_false, hd128]
  have E := s1walk_epd c w c.regime acc va s0 t (envOf H) permRel
    (mkS1Env H maRel _ (opRel c) (opOk H) acc I.nonsecure hva) ht hepd f
  refine RunsE.bind (RunsE.bind (RunsE.mono (RunsE.lift E) (fun r t1 hr => RunsE.pure ?_) (fun _ _ h
      => h)))
  obtain ⟨g1, hr1⟩ := hr
  dsimp only
  rw [hr1]
  simp only [show (Fault.Fault_Translation != Fault.Fault_None) = true from rfl, ite_true]
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun ad t2 g2 => RunsE.throw ?_))
  exact K ad t2 (g1.trans g2)

theorem InScopeV2NF.leafBase {s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} (I : InScopeV2NF s va acc c)
    (R : Result) : InScopeV2NF (leafBase acc R s) va acc c := by
  unfold Proof.leafBase; split
  · exact I.regsAt _
  · exact I

theorem s1translate_class {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 : S1TTWParams}
    (F : CfgFacts s va c wp0) (hs0 : s.regs = s0.regs) {acc : AccessDescriptor} (I : InScopeV2NF s va
        acc c)
    (hk : TranslateKind acc.acctype) (aligned : Bool)
    (f : FaultRecord) (hf : f.statuscode = Fault.Fault_None) (t : State) (ht : t.regs = s0.regs) (hm
        : t.mem = s.mem) :
    Runs (AArch64_S1Translate f c.regime va aligned acc) t (fun r u =>
      (r.1.statuscode = Fault.Fault_Translation ∧ Frame t u) ∨
      User.S1PostClass s va acc aligned c f t r u) := by
  rw [funext (Loop.StageLoopBodies.s1_source f c.regime va aligned acc)]
  refine Runs.run ?_
  simp only []
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ t1 g1 =>
    RunsE.liftFrame (FrameOk.undefAccD _) fun da t2 g2 => ?_))
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ t3 g3 =>
    RunsE.liftFrame (FrameOk.undefBool _) fun b1 t4 g4 => ?_))
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ t5 g5 =>
    RunsE.liftFrame (FrameOk.undefBool _) fun b2 t6 g6 => ?_))
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ t7 g7 =>
    RunsE.liftFrame (FrameOk.undefTLBL _) fun _ t8 g8 => ?_))
  have G8 : Frame t t8 := g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans (g7.trans
      g8))))))
  have hs8 : t8.regs = s0.regs := by rw [G8.1, ht]
  have hen : EvalTo (AArch64_S1Enabled c.regime acc.acctype) s0 true :=
    EvalTo.ofDetH (s1en_det _ F.v1 _ s0) I.s1on hs0
  refine RunsE.bind (RunsE.lift (Runs.ofEvalTo hen hs8 fun t9 g9 => ?_))
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  have hs9 : t9.regs = s0.regs := by rw [g9.1, hs8]
  rw [I.nonsecure]
  obtain ⟨w, t10, hrun, g10, hw⟩ := wp_det F hs0 t9 hs9
  refine RunsE.bind (RunsE.lift ⟨w, t10, hrun, ?_⟩)
  have hd128 : w.d128 = 0#1 := by
    have hp := hw; simp only [wpProj, Prod.mk.injEq] at hp
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, p13, -⟩ := hp
    have zero := F.zero; simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at zero
    rw [p13, zero.1]
  have H : L4Hyp s s0 va c wp0 w := ⟨F, hs0, hw, disch_ok _ F.v1 va t9 w t10 hrun hd128,
    by rw [← hs0]; exact ⟨I.execEL0, I.aarch64, I.aa64el0, I.noA32⟩⟩
  have hs10 : t10.regs = s0.regs := by rw [g10.1, hs9]
  obtain ⟨mn, mx, hmn, hmx, h3, h4⟩ := txsz_eval H
  refine RunsE.bind (RunsE.lift (Runs.ofEvalTo hmn hs10 fun t11 g11 => ?_))
  have hs11 : t11.regs = s0.regs := by rw [g11.1, hs10]
  refine RunsE.bind (RunsE.lift (Runs.ofEvalTo hmx hs11 fun t12 g12 => ?_))
  have hs12 : t12.regs = s0.regs := by rw [g12.1, hs11]
  refine RunsE.bind (RunsE.lift (Runs.ofEvalTo (txszFaults_eval H) hs12 fun t13 g13 => ?_))
  have hs13 : t13.regs = s0.regs := by rw [g13.1, hs12]
  simp only [Bool.false_eq_true, ite_false]
  rw [txsz_clamp w mn mx h3 h4, H.vaOOR acc aligned, H.e0pd, I.el0]
  simp only [beq_self_eq_true, Bool.true_and]
  have G13 : Frame t t13 := G8.trans (g9.trans (g10.trans (g11.trans (g12.trans g13))))
  by_cases hv : c.vaOutOfRange (accessOf acc aligned) va = true
  · simp only [hv, ite_true]
    refine RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun ad t14 g14 => RunsE.pure ?_)
    exact Or.inr (User.S1PostClass.early (by simp [hv]) (G13.trans g14) _ rfl rfl rfl rfl rfl)
  simp only [hv, Bool.false_eq_true, ite_false]
  by_cases he : c.e0pd = true
  · simp only [he, ite_true]
    refine RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun ad t14 g14 => RunsE.pure ?_)
    exact Or.inr (User.S1PostClass.early (by simp [he]) (G13.trans g14) _ rfl rfl rfl rfl rfl)
  simp only [he, Bool.false_eq_true, ite_false]
  have htme : ∀ u : State, HaveTME () u = .ok (featureAt u.regs .FEAT_TME) u := fun u => by
    unfold HaveTME; exact Exception.isFeatureImplemented_run _ _
  have hsve : ∀ u : State, HaveSVE () u = .ok (featureAt u.regs .FEAT_SVE) u := fun u => by
    unfold HaveSVE; exact Exception.isFeatureImplemented_run _ _
  obtain ⟨htr, -⟩ := I.plain
  refine RunsE.bind (RunsE.bind (RunsE.lift ⟨_, t13, htme t13, ?_⟩))
  dsimp only
  simp only [pure_bind, htr, Bool.and_false]
  refine RunsE.pure ?_
  simp only [Bool.false_eq_true, ite_false]
  refine RunsE.bind (RunsE.bind (RunsE.lift ⟨_, t13, hsve t13, ?_⟩))
  dsimp only
  refine RunsE.pure ?_
  split
  · refine RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun ad t14 g14 => RunsE.pure ?_)
    exact Or.inl ⟨rfl, G13.trans g14⟩
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ t14 g14 =>
    RunsE.liftFrame (FrameOk.undefAD _) fun dip t15 g15 => ?_))
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ t16 g16 =>
    RunsE.liftFrame (FrameOk.undefTTWS _) fun ws t17 g17 => ?_))
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ t18 g18 =>
    RunsE.liftFrame (FrameOk.undefBvAt _ _) fun desc t19 g19 => ?_))
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ t20 g20 =>
    RunsE.liftFrame (FrameOk.undefBvAt _ _) fun nd t21 g21 => ?_))
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ t22 g22 =>
    RunsE.liftFrame (FrameOk.undefBvAt _ _) fun md t23 g23 => ?_))
  have GL : Frame t t23 := G13.trans (g14.trans (g15.trans (g16.trans (g17.trans (g18.trans
      (g19.trans
    (g20.trans (g21.trans (g22.trans g23)))))))))
  have hsL : t23.regs = s0.regs := by rw [GL.1, ht]
  have hmL : t23.mem = s.mem := by rw [GL.2.1, hm]
  have hmo : memOf t23 = memOf s := by unfold memOf; rw [hmL]
  rw [s1_body_clamp c.regime va aligned acc w mn mx h3 h4]
  have hvf : c.vaOutOfRange (accessOf acc aligned) va = false := Bool.eq_false_iff.mpr hv
  have hef : c.e0pd = false := Bool.eq_false_iff.mpr he
  by_cases hepd : c.epd = true
  · refine RunsE.bind (s1loop_epdV2 H I ⟨_,
      hvf⟩ aligned hepd _ _ _ _ _ _ _ _ _ t23 hsL fun ad t' g => ?_)
    exact Or.inr (User.S1PostClass.early (by simp [hepd]) (GL.trans g) _ rfl rfl rfl rfl rfl)
  have hepf : c.epd = false := Bool.eq_false_iff.mpr hepd
  have hpre : (c.epd || c.vaOutOfRange (accessOf acc
      aligned) va || c.e0pd) = false := by simp [hepf, hvf, hef]
  have hpreT : (c.epd || c.vaOutOfRange (accessOf acc true) va || c.e0pd) = false := by
    rw [← vaOOR_aligned c acc aligned]; exact hpre
  refine RunsE.bind (s1loopV2 H I hk aligned hpreT _ _ _ _ _ _ _ _ _ (by exact hf) t23 hsL hmL ?_
    (fun H' => accTTE_ok H' acc) ?_)
  · intro k l t' evs ad hw hfe hl
    rw [hmo] at hw hl
    exact Or.inr (User.S1PostClass.walkErr hpre hw (by simpa using GL.ev.trans hfe) hl _ (faultCode_eq
        k) rfl rfl rfl rfl)
  · intro x u hx
    obtain ⟨lvl, a, d, tp, p, f2, af, db, evs, cas, hw, hlog, hleaf, hpr, hf2, hfault, hflags, hfu,
        hcas⟩ := hx
    rw [hmo] at hw hlog
    obtain ⟨da', ipa', dsc', f2', md', nd', a64', al2', ws'⟩ := x
    simp only at hf2 hleaf
    subst hf2
    have hsu : u.regs = (regsAt acc d s0).regs := hfu.1.trans (regsAt_regs hsL)
    have E : S1Env (envOf H) acc va permRel := mkS1Env H maRel _ (opRel c) (opOk
        H) acc I.nonsecure ⟨_, hvf⟩
    have prem : f2'.statuscode = Fault.Fault_None →
        (lvl = 3 ∨ c.blockOK lvl = true) ∧ ws'.level = (lvl : Int) ∧
        ws'.baseaddress.address.toNat = c.leafBase lvl d.toNat ∧ ws'.baseaddress.paspace =
            PASpace.PAS_NonSecure ∧
        (ws'.contiguous == 1#1) = c.contiguous lvl d.toNat ∧
        (let attrs := c.attrs (accessOf acc aligned) d.toNat
         maRel attrs.mairByte (BitVec.ofNat 2 attrs.sh) ws'.memattrs) := fun _ =>
      ⟨hleaf.leaf, hleaf.level, hleaf.base, hleaf.pas,
        by rw [hleaf.contiguous]; exact E.cbVal d lvl,
        leaf_maRel H acc aligned d ws'.memattrs hleaf.memattrs⟩
    refine RunsE.mono (s1Tail_class (H.regsAt acc d) acc (I.regsAt
        d) aligned lvl d ws' da' ipa' dsc' f2' md' nd' a64' al2' prem u hsu)
      (fun r u' hr => ?_) (fun _ _ h => h.elim)
    obtain ⟨g', hr1, hrA⟩ := hr
    obtain ⟨hreads, hleafR, alt, halt, hupd, hout⟩ :=
      leaf_altV2 c (memOf s) acc hk aligned va _ (by exact
          hf) hpre lvl a d tp hw f2' af db hfault hflags
    refine Or.inr ⟨alt, halt, [] ++ (evs ++ cas), ?_, ?_, ?_, ?_⟩
    · obtain ⟨o, up⟩ := alt
      cases o with
      | ok pa ats nG gp =>
        obtain ⟨hs2, hpa, hat, hng, hgp⟩ := hout
        simp only [S1Out]
        refine ⟨by rw [hr1]; exact hs2, ?_⟩
        subst hpa hat hng hgp
        exact (Agrees_regsAt acc d s va c _ _).1 (hrA hs2).1
      | fault k l =>
        obtain ⟨h1, h2, h3⟩ := hout
        simp only [S1Out]
        rw [hr1]
        have fields : f2'.secondstage = false ∧ f2'.gpcf.gpf = f.gpcf.gpf := by
          dsimp only at hfault
          by_cases alignedFault : alignFault c acc aligned d = true
          · rw [ite_eq_left alignedFault] at hfault
            have sourceEq := hfault.2 (by rfl)
            rw [sourceEq]
            exact ⟨rfl, rfl⟩
          · rw [ite_eq_right alignedFault] at hfault
            have hp := hfault.1 (by change (f.statuscode == Fault.Fault_None) = true; rw [hf]; rfl)
            exact ⟨hp.2.2.1, hp.2.2.2.1⟩
        exact ⟨h1, h2, h3, fields.1, fields.2⟩
    · obtain ⟨o, up⟩ := alt
      cases o with
      | ok pa ats nG gp =>
        obtain ⟨hs2, hpa, hat, hng, hgp⟩ := hout
        subst hat
        exact (hrA hs2).2
      | fault k l => trivial
    · rw [hupd]
      simp only [leafBase, hleafR]
      exact ((GL.ev.regsAt acc d).then_upd hfu).then_frame g'
    · rw [hupd, List.nil_append, memAccesses_append, ReadsLog.mem _ _ hlog, hcas, ← hreads]
      cases leafUpdate a d af db <;> rfl

theorem fullTranslate_nf {s : State} {va : BitVec 64} {c : Cfg} {wp0 : S1TTWParams}
    (F : CfgFacts s va c wp0) {acc : AccessDescriptor} (I : InScopeV2NF s va acc c)
    (hk : TranslateKind acc.acctype) (aligned : Bool) (t : State) (ht : t.regs = s.regs) (hm : t.mem = s.mem) :
    Runs (AArch64_FullTranslate va acc aligned) t (fun ad u =>
      (IsFault ad = true ∧ Frame t u) ∨
      let R := translate c (memOf s) (accessOf acc aligned) va
      ∃ alt ∈ R.alts, ∃ evs, FullOut s va acc c alt.outcome ad ∧ User.classAt alt.outcome ad ∧
          FrameUpd c.ee (leafBase acc R t) u evs alt.update ∧
        memAccesses evs = accessesOf R alt.update) := by
  have hreg : EvalTo (TranslationRegime acc.el) s c.regime := by
    rw [I.el0]; exact EvalTo.ofDetH (regime0_det s) F.regime rfl
  generalize hR : translate c (memOf s) (accessOf acc aligned) va = R
  obtain ⟨e, he, hne⟩ := (F.leafBase acc R).el2
  have hel2 : EvalTo (EL2Enabled ()) (leafBase acc R s) e := EvalTo.ofDetH (el2Enabled_det _) he rfl
  unfold AArch64_FullTranslate
  refine Runs.bind (Runs.frameOk (by frame_tac2) fun _ t1 f1 => ?_)
  refine Runs.bind (Runs.evalTo hreg (f1.1.trans ht) fun t2 f2 => ?_)
  refine Runs.bind (Runs.regsQ (noFault1_fields_q acc s) (f2.1.trans (f1.1.trans ht)) fun f t3 f3 hf => ?_)
  refine Runs.bind (Runs.frameOk (by frame_tac2) fun _ t4 f4 => ?_)
  have f14 : Frame t t4 := f1.trans (f2.trans (f3.trans f4))
  refine Runs.bind (Runs.mono (s1translate_class F rfl I hk aligned f hf.1 t4 (f14.1.trans ht) (f14.2.1.trans hm))
    fun r u hp => ?_)
  rcases hp with ⟨hft, hfr⟩ | hp
  · obtain ⟨fault, ipa⟩ := r
    simp only at hft
    have hne' : (fault.statuscode != Fault.Fault_None) = true := by rw [hft]; rfl
    simp only [hne', ↓reduceIte]
    have hu : u.regs = s.regs := hfr.1.trans (f14.1.trans ht)
    exact Runs.regsQ (createFaulty_q va fault _) hu fun ad u2 f5 had =>
      Or.inl ⟨by unfold IsFault; rw [had, hft]; rfl, f14.trans (hfr.trans f5)⟩
  · obtain ⟨alt, halt, evs, hout, hclass, hupd, hacc⟩ := hp
    simp only [hR] at halt hupd hacc
    obtain ⟨fault, ipa⟩ := r
    have hupd' : FrameUpd c.ee (leafBase acc R t) u ([] ++ evs) alt.update :=
      FrameEv.then_upd ((Frame.ev f14).leafBase acc R) hupd
    rw [List.nil_append] at hupd'
    have hu : u.regs = (leafBase acc R s).regs := hupd'.1.trans (leafBase_regs ht)
    unfold S1Out at hout
    split at hout
    · rename_i pa a nG gp ho
      obtain ⟨hn, hag⟩ := hout
      have hfin : ∀ u', Frame u u' → (∃ alt ∈ R.alts, ∃ evs, FullOut s va acc c alt.outcome ipa ∧
          User.classAt alt.outcome ipa ∧
          FrameUpd c.ee (leafBase acc R t) u' evs alt.update ∧ memAccesses evs = accessesOf R alt.update) :=
        fun u' g =>
        ⟨alt, halt, evs, by rw [ho]; exact ⟨hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2⟩,
          hclass, hupd'.then_frame g, hacc⟩
      have hn' : (fault.statuscode != Fault.Fault_None) = false := by simp only at hn; rw [hn]; rfl
      simp only [hn', Bool.false_eq_true, ↓reduceIte]
      refine Runs.bind (Runs.evalTo hel2 hu fun u1 g1 => ?_)
      refine Runs.bind (Runs.assert (by rw [I.nonsecure]; rfl) ?_)
      rcases regime_v1_cases F.v1 with hr | hr
      · rw [hr]; refine Runs.bind (Runs.pure ?_); exact Runs.pure (Or.inr (hfin u1 g1))
      · rw [hr]
        have he0 : e = false := by rw [hr] at hne; simpa [isEL10] using hne
        refine Runs.bind (Runs.evalTo hel2 (g1.1.trans hu) fun u2 g2 => ?_)
        rw [he0]; exact Runs.pure (Or.inr (hfin u2 (g1.trans g2)))
    · rename_i k l ho
      obtain ⟨hk', hl, ha, stage, gpc⟩ := hout
      have hne' : (fault.statuscode != Fault.Fault_None) = true := by rw [hk']; cases k <;> rfl
      simp only [hne', ↓reduceIte]
      exact Runs.regsQ (createFaulty_q va fault _) hu fun ad u2 f5 had =>
        Or.inr ⟨alt, halt, evs, by rw [ho]; exact ⟨had ▸ hk', had ▸ hl, had ▸ (ha.trans hf.2.1),
          had ▸ stage, had ▸ (gpc.trans hf.2.2.2)⟩, by rw [ho]; trivial, hupd'.then_frame f5, hacc⟩

theorem translateAddress_nf {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (I : InScopeV2NF s va acc c) (hk : TranslateKind acc.acctype) (aligned : Bool) (size : Int) :
    Runs (AArch64_TranslateAddress va acc aligned size) s (fun ad u =>
      (IsFault ad = true ∧ u.regs = s.regs ∧ u.mem = s.mem ∧
        ∃ evs, u.events.toList = s.events.toList ++ evs ∧ memAccesses evs = []) ∨
      let R := translate c (memOf s) (accessOf acc aligned) va
      ∃ alt ∈ R.alts, ∃ evs, Agrees s va acc c alt.outcome ad ∧
        FrameUpd c.ee (leafBase acc R s) u evs alt.update ∧
        memAccesses evs = accessesOf R alt.update) := by
  obtain ⟨wp0, F⟩ := cfgAt_facts I.cfg
  have hcss : RegsFrameOk (CurrentSecurityState ()) s :=
    RegsFrameOk.ofEvalTo (EvalTo.ofDetH (css_det s) I.curSS rfl)
  have hreg : EvalTo (TranslationRegime acc.el) s c.regime := by
    rw [I.el0]; exact EvalTo.ofDetH (regime0_det s) F.regime rfl
  have hnv : (acc.acctype == AccessType.AccessType_NV2) = false := by
    rcases hk with h | h | h | h <;> rw [h] <;> rfl
  have hrme0 : EvalTo (HaveRME ()) s false := EvalTo.ofDetH (rme_det _) F.rme rfl
  unfold AArch64_TranslateAddress
  refine Runs.bind (Runs.evalTo (EvalTo.readPure _ _) rfl fun t1 f1 => ?_)
  simp only [I.noSPE, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.evalTo hreg f1.1 fun t2 f2 => ?_)
  refine Runs.bind (Runs.regsFrameOk (startInfo_ok s hcss c.regime F.v1 _ _ _ _)
    (f2.1.trans f1.1) fun tsi t3 f3 => ?_)
  refine Runs.bind (Runs.startT tsi fun t4 e4 => ?_)
  have e14 : FrameEv s t4 [Event.translationStart tsi] := by
    simpa only [List.nil_append] using (Frame.ev (f1.trans (f2.trans f3))).trans e4
  refine Runs.bind (Runs.mono (fullTranslate_nf F I hk aligned t4 e14.1 e14.2.1) fun r u hp => ?_)
  rcases hp with ⟨hflt, hfr⟩ | hp
  · have hu : u.regs = s.regs := hfr.1.trans e14.1
    have hmem : u.mem = s.mem := hfr.2.1.trans e14.2.1
    have hc1 : (!IsFault r && acc.acctype != AccessType.AccessType_IFETCH) = false := by
      simp only [hflt]; rfl
    simp only [hc1, Bool.false_eq_true, ↓reduceIte, pure_bind]
    refine Runs.bind (Runs.bind (Runs.evalTo hrme0 hu fun u2 g2 => ?_))
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine Runs.pure ?_
    have hc2 : (!IsFault r && acc.acctype == AccessType.AccessType_IFETCH) = false := by
      simp only [hflt]; rfl
    simp only [hc2, Bool.false_eq_true, ↓reduceIte, pure_bind]
    refine Runs.bind (Runs.evalTo (EvalTo.readPure _ _) (g2.1.trans hu) fun u3 g3 => ?_)
    simp only [I.noSPE, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine Runs.bind (Runs.endT _ fun u4 e4' => Runs.pure ?_)
    have hev_tot := ((e14.trans hfr.ev).trans (Frame.ev (g2.trans g3))).trans e4'
    exact Or.inl ⟨hflt, e4'.1.trans (g3.1.trans (g2.1.trans hu)),
      e4'.2.1.trans (g3.2.1.trans (g2.2.1.trans hmem)),
      _, hev_tot.2.2.1, rfl⟩
  · obtain ⟨alt, halt, evs, hout, _, hupd, hacc⟩ := hp
    let R := translate c (memOf s) (accessOf acc aligned) va
    have hupd' : FrameUpd c.ee (leafBase acc R s) u ([Event.translationStart tsi] ++ evs) alt.update :=
      FrameEv.then_upd (e14.leafBase acc R) hupd
    have hu : u.regs = (leafBase acc R s).regs := hupd'.1
    have I' : InScopeV2NF (leafBase acc R s) va acc c := I.leafBase R
    have hrme : EvalTo (HaveRME ()) (leafBase acc R s) false :=
      EvalTo.ofDetH (rme_det _) (F.leafBase acc R).rme rfl
    obtain ⟨⟨g, hg, hgq⟩, hh⟩ := I'.debugQuiet
    have hgE := EvalTo.ofDetH (gde_det _) hg rfl
    have hhE := EvalTo.ofDetH (halt_det _) hh rfl
    unfold FullOut at hout
    split at hout
    · rename_i pa a nG gp ho
      obtain ⟨hn, hpa, hsp, hat⟩ := hout
      have hnf : IsFault r = false := by simp only [IsFault, hn]; rfl
      by_cases hb : (acc.acctype == AccessType.AccessType_IFETCH) = false
      · have hc1 : (!IsFault r && acc.acctype != AccessType.AccessType_IFETCH) = true := by
          simp only [hnf, bne, hb]; rfl
        simp only [hc1, ↓reduceIte]
        refine Runs.bind (Runs.bind (Runs.regsQ (checkDebug_q va acc size hnv hgE hgq hhE) hu
          fun fd u1 g1 hfd => Runs.pure ?_))
        refine Runs.bind (Runs.bind (Runs.evalTo hrme (g1.1.trans hu) fun u2 g2 => ?_))
        simp only [Bool.false_and, pure_bind, Bool.false_eq_true, ↓reduceIte]
        refine Runs.pure ?_
        simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, hb, Bool.and_false]
        refine Runs.bind (Runs.evalTo (EvalTo.readPure _ _) (g2.1.trans (g1.1.trans hu)) fun u3 g3 => ?_)
        simp only [I'.noSPE, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        refine Runs.bind (Runs.endT _ fun u4 e4' => Runs.pure ?_)
        refine Or.inr ⟨alt, halt, _, ?_, (hupd'.then_frame (g1.trans (g2.trans g3))).then_ev e4',
          by rw [memAccesses_markers, hacc]⟩
        rw [ho]; exact ⟨zeroExtend_self va, hfd.1, hpa, hsp, hat⟩
      · have hc1 : (!IsFault r && acc.acctype != AccessType.AccessType_IFETCH) = false := by
          simp only [hnf, bne, hb]; rfl
        simp only [hc1, Bool.false_eq_true, ↓reduceIte, pure_bind]
        refine Runs.bind (Runs.bind (Runs.evalTo hrme hu fun u2 g2 => ?_))
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        refine Runs.pure ?_
        have hbt : (acc.acctype == AccessType.AccessType_IFETCH) = true := by cases h : (acc.acctype == AccessType.AccessType_IFETCH) <;> simp_all
        simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, hnf, hbt, Bool.not_false, Bool.and_self]
        refine Runs.bind (Runs.bind (Runs.regsQ (checkDebug_q va acc size hnv hgE hgq hhE) (g2.1.trans hu)
          fun fd u1 g1 hfd => Runs.pure ?_))
        refine Runs.bind (Runs.evalTo (EvalTo.readPure _ _) (g1.1.trans (g2.1.trans hu)) fun u3 g3 => ?_)
        simp only [I'.noSPE, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        refine Runs.bind (Runs.endT _ fun u4 e4' => Runs.pure ?_)
        refine Or.inr ⟨alt, halt, _, ?_, (hupd'.then_frame (g2.trans (g1.trans g3))).then_ev e4',
          by rw [memAccesses_markers, hacc]⟩
        rw [ho]; exact ⟨zeroExtend_self va, hfd.1, hpa, hsp, hat⟩
    · rename_i k l ho
      obtain ⟨hk', hl, ha, _, _⟩ := hout
      have hf : IsFault r = true := by simp only [IsFault, hk']; cases k <;> rfl
      have hc1 : (!IsFault r && acc.acctype != AccessType.AccessType_IFETCH) = false := by
        simp only [hf]; rfl
      simp only [hc1, Bool.false_eq_true, ↓reduceIte, pure_bind]
      refine Runs.bind (Runs.bind (Runs.evalTo hrme hu fun u2 g2 => ?_))
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine Runs.pure ?_
      have hc2 : (!IsFault r && acc.acctype == AccessType.AccessType_IFETCH) = false := by
        simp only [hf]; rfl
      simp only [hc2, Bool.false_eq_true, ↓reduceIte, pure_bind]
      refine Runs.bind (Runs.evalTo (EvalTo.readPure _ _) (g2.1.trans hu) fun u3 g3 => ?_)
      simp only [I'.noSPE, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine Runs.bind (Runs.endT _ fun u4 e4' => Runs.pure ?_)
      refine Or.inr ⟨alt, halt, _, ?_, (hupd'.then_frame (g2.trans g3)).then_ev e4',
        by rw [memAccesses_markers, hacc]⟩
      rw [ho]; exact ⟨zeroExtend_self va, hk', hl, ha⟩

end IsaWitness.ModelIface.Arch.Origins.SveNf
