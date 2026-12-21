/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.OpenIgp
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
import IsaWitness.ModelIface.Arch.Translate.Internal.PropsFault
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcScope
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcLoop
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcS1
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcPerms
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcAlignment
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcAlt
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.TopFull
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.TopAddr

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hIgp : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate.Loop.StageLoopBodies

namespace IsaWitness.ModelIface.Arch.Origins.GprTag

/-- `DcScope` without `acc.tagaccess = false` (handles both `FEAT_MTE = true` and `false`). -/
structure GprTagScope (s : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg) : Prop where
  cfg : cfgAt s va = some c
  el0 : acc.el = EL0
  nonsecure : acc.ss = SecurityState.SS_NonSecure
  kind : acc.acctype = .AccessType_GPR
  plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
    acc.ls64 = false ∧ acc.a32lsmd = false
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

private theorem frameOk_undefRange (l : ChoiceLabel) (lo hi : Int) (h : lo ≤ hi) :
    FrameOk (undefined_range_at l lo hi : SailM Int) := fun t => by
  unfold undefined_range_at PreSail.undefined_range_at PreSail.chooseAt
  simp only [h, ite_true, Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, Functor.map, EStateM.map, get, MonadState.get, getThe, MonadStateOf.get]
  exact ⟨_, _, rfl, Frame.refl t⟩

private theorem cu_devicetagstore_frame (t : State) :
    Runs (ConstrainUnpredictable Unpredictable.Unpredictable_DEVICETAGSTORE) t (fun _ u => Frame t u) := by
  unfold ConstrainUnpredictable C47PickDEVICETAGSTORE
  dsimp only
  refine Runs.bind (Runs.frameOk (FrameOk.bind (FrameOk.occ _) fun l =>
    FrameOk.map _ (frameOk_undefRange l 0 1 (by omega))) fun _ t1 f1 => ?_)
  exact Runs.pure f1

private def gprTagAlignFault (c : Cfg) (acc : AccessDescriptor) (d : BitVec 64) : Bool :=
  acc.write && (c.attrs (accessOf acc true) d.toNat).device

private theorem gpr_alignment_tag {s s0 : State} {va : BitVec 64} {c : Cfg} {w : S1TTWParams}
    {acc : AccessDescriptor} (scope : GprTagScope s va acc c)
    (d : BitVec 64) (m : MemoryAttributes)
    (attrs : let a := c.attrs (accessOf acc true) d.toNat; maRel a.mairByte (BitVec.ofNat 2 a.sh) m) :
    RegsRuns (AArch64_S1HasAlignmentFault acc true w.ntlsmd m) s0
      (fun b => b = true → gprTagAlignFault c acc d = true) := by
  intro t _
  have dev := maRel_device attrs
  obtain ⟨_, _, _, _, noLdSm⟩ := scope.plain
  have fetch : (acc.acctype == AccessType.AccessType_IFETCH) = false := by rw [scope.kind]; rfl
  have dcz : (acc.acctype == AccessType.AccessType_DCZero) = false := by rw [scope.kind]; rfl
  have mteRun : HaveMTEExt () t = .ok (featureAt t.regs .FEAT_MTE) t := by
    rw [HaveMTEExt, feature_run]
  unfold AArch64_S1HasAlignmentFault
  simp only [fetch, Bool.false_eq_true, ite_false, noLdSm, Bool.false_and,
    bind_assoc, pure_bind]
  refine Runs.bind ⟨_, t, mteRun, ?_⟩
  by_cases hw2 : ((featureAt t.regs .FEAT_MTE && acc.tagaccess) && acc.write) = true
  · simp only [hw2, ite_true]
    have haccw : acc.write = true := (Bool.and_eq_true _ _).mp hw2 |>.2
    by_cases hdev : (m.memtype == MemType.MemType_Device) = true
    · simp only [hdev, ite_true]
      refine Runs.bind (Runs.mono (cu_devicetagstore_frame t) fun _ u fu => Runs.pure ⟨fu, fun _ => ?_⟩)
      simp only [gprTagAlignFault, haccw, Attrs.device, ← dev, hdev]; rfl
    · simp only [hdev, Bool.false_eq_true, ite_false]
      exact Runs.pure ⟨Frame.refl t, fun h => by cases h⟩
  · simp only [hw2, Bool.false_eq_true, ite_false, dcz, Bool.not_true, Bool.and_false]
    exact Runs.pure ⟨Frame.refl t, fun h => by cases h⟩

private theorem GprTagScope.regsAt {s : State} {va : BitVec 64} {c : Cfg} {acc : AccessDescriptor}
    (I : GprTagScope s va acc c) (d : BitVec 64) :
    GprTagScope (Proof.regsAt acc d s) va acc c := by
  have hnf : (acc.acctype == AccessType.AccessType_IFETCH) = false := by rw [I.kind]; rfl
  simpa only [Proof.regsAt, hnf, Bool.false_eq_true, ite_false] using I

private def gprTagPermResult (c : Cfg) (acc : AccessDescriptor) (d : BitVec 64) (tab : TablePerms)
    (fault f2 : FaultRecord) : Prop :=
  permissionResult c (accessOf acc true) d tab fault f2 ∨
    (acc.tagaccess = true ∧
      f2.level = fault.level ∧ f2.access = fault.access ∧ f2.statuscode = Fault.Fault_Permission ∧ f2.secondstage = fault.secondstage ∧ f2.gpcf.gpf = fault.gpcf.gpf)

private theorem gpr_checkPerms_tag {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams}
    (hyp : L4Hyp s s0 va c wp0 w) (acc : AccessDescriptor) (scope : GprTagScope s va acc c)
    (fault : FaultRecord) (ws : TTWState) (p : Permissions) (d : BitVec 64) (tab : TablePerms)
    (relTable : permRel p tab) (relLeaf : opRel c p d ws.permissions)
    (_ : let a := c.attrs (accessOf acc true) d.toNat; maRel a.mairByte (BitVec.ofNat 2 a.sh) ws.memattrs) :
    RegsRuns (AArch64_S1CheckPermissions fault c.regime ws w acc) s0 (gprTagPermResult c acc d tab fault) := by
  intro s1 hs1
  let expected := c.el0Perms tab d.toNat
  have projected := perms_from_leaf relTable relLeaf
  have controls := compute_source hyp ws acc scope.el0 scope.nonsecure
  dsimp only at projected controls
  rw [← projected] at controls
  change Runs _ s1 (fun f t => Frame s1 t ∧ gprTagPermResult c acc d tab fault f)
  unfold AArch64_S1CheckPermissions
  refine Runs.bind (Runs.regsRuns controls hs1 fun p' s2 frame facts => ?_)
  obtain ⟨rd, wr, _, overlay⟩ := facts
  have nr : (p'.r == 0#1) = !expected.r := by rw [rd, zeroOfBool]
  have nw : (p'.w == 0#1) = !expected.w := by rw [wr, zeroOfBool]
  have e0 : (acc.el == EL0) = true := by rw [scope.el0]; rfl
  have nf : (acc.acctype == AccessType.AccessType_IFETCH) = false := by rw [scope.kind]; rfl
  have dc : (acc.acctype == AccessType.AccessType_DC) = false := by rw [scope.kind]; rfl
  have ic : (acc.acctype == AccessType.AccessType_IC) = false := by rw [scope.kind]; rfl
  have gc : (acc.acctype == AccessType.AccessType_GCS) = false := by rw [scope.kind]; rfl
  have gcsRun : HaveGCS () s2 = .ok (featureAt s2.regs .FEAT_GCS) s2 := by
    rw [HaveGCS, feature_run]
  simp only [nf, dc, ic, gc, overlay, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false,
    e0, ite_true, nr, nw]
  refine Runs.bind (Runs.bind ⟨_, s2, gcsRun, Runs.pure ?_⟩)
  simp only [Bool.false_eq_true, ite_false]
  refine Runs.pure ⟨frame, ?_⟩
  dsimp only [expected] at nr nw ⊢
  cases hr : (acc.read && !(c.el0Perms tab d.toNat).r)
  · simp only [Bool.false_eq_true, ite_false]
    cases hw : (acc.write && !(c.el0Perms tab d.toNat).w)
    · simp only [Bool.false_eq_true, ite_false]
      cases hta : acc.tagaccess
      · simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
        exact Or.inl (by simp [permissionResult, accessOf, nf, hr, hw, hyp.zero.2.2.1])
      · by_cases hct : ((acc.write && true) && (ws.memattrs.tags == MemTagType.MemTag_CanonicallyTagged)) = true
        · simp only [hct, ite_true]
          exact Or.inr ⟨hta, rfl, rfl, rfl, rfl, rfl⟩
        · simp only [hct, Bool.false_eq_true, ite_false]
          exact Or.inl (by simp [permissionResult, accessOf, nf, hr, hw, hyp.zero.2.2.1])
    · simp only [ite_true]
      exact Or.inl (by simp [permissionResult, accessOf, nf, hr, hw, hyp.zero.2.2.1])
  · simp only [ite_true]
    exact Or.inl (by simp [permissionResult, accessOf, nf, hr, hyp.zero.2.2.1])

def GprTagEvidence (c : Cfg) (m : PhysMem) (acc : AccessDescriptor) (va : BitVec 64)
    (o : Translate.Outcome) (u : Option LeafUpdate) : Prop :=
  (∀ pa ats ng gp, o = .ok pa ats ng gp →
    ∃ alt, alt ∈ (translate c m (accessOf acc true) va).alts ∧ alt.outcome = o ∧ alt.update = u) ∧
  (∀ k l, o = .fault k l → l ≤ 3) ∧
  (∀ lu, u = some lu → ∃ ac alt, alt ∈ (translate c m ac va).alts ∧ alt.update = some lu)

private theorem gpr_perm_fault_update {c : Cfg} {m : PhysMem} {acc : AccessDescriptor}
    {va : BitVec 64} {lvl a : Nat} {d : BitVec 64} {tp : TablePerms}
    {f2 : FaultRecord} {af db : Bool}
    (hk : acc.acctype = .AccessType_GPR)
    (hperm : f2.statuscode = Fault.Fault_Permission)
    (hpre : (c.epd || c.vaOutOfRange (accessOf acc true) va || c.e0pd) = false)
    (hw : (c.walkFrom m va 4 c.startLevel c.tableBase0 {}).2 = .ok (lvl, a, d, tp))
    (hflags : descriptorFlagsRel c acc f2 d (af, db)) :
    ∀ lu, leafUpdate a d af db = some lu →
      ∃ ac alt, alt ∈ (translate c m ac va).alts ∧ alt.update = some lu := by
  intro lu hup
  obtain ⟨b, w, _, hdb, ha, hd⟩ := hflags
  have hw0 : w = false := by
    cases hw' : w with
    | false => rfl
    | true =>
      rw [hw'] at hdb
      unfold dbAllowed at hdb
      rw [hperm] at hdb
      exact absurd hdb (by decide)
  change db = _ at hd
  rw [hw0, Bool.and_false] at hd
  subst db
  cases af with
  | false => rw [leafUpdate_ff] at hup; contradiction
  | true =>
    have hha : c.ha = true := by
      change true = (c.ha && b) at ha
      cases h : c.ha <;> simp [h] at ha ⊢
    let ac0 : Access := ⟨false, false, false, true⟩
    have hpre0 : (c.epd || c.vaOutOfRange ac0 va || c.e0pd) = false := by
      have hvo : c.vaOutOfRange ac0 va = c.vaOutOfRange (accessOf acc true) va := by
        unfold Cfg.vaOutOfRange Cfg.addrTop accessOf; rw [hk]; rfl
      rw [hvo]; exact hpre
    refine ⟨ac0, ?_⟩
    generalize hW : c.walkFrom m va 4 c.startLevel c.tableBase0 {} = W at hw
    obtain ⟨rs, wr⟩ := W
    simp only at hw
    subst wr
    simp only [translate, hpre0, hW, Bool.false_eq_true, ite_false, ac0,
      Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false, hha]
    exact ⟨_, List.mem_singleton_self _, hup⟩

private theorem gpr_leaf_alt_tag (c : Cfg) (m : PhysMem) (acc : AccessDescriptor)
    (hk : acc.acctype = .AccessType_GPR) (va : BitVec 64) (f : FaultRecord) (hf : f.statuscode = Fault.Fault_None)
    (hpre : (c.epd || c.vaOutOfRange (accessOf acc true) va || c.e0pd) = false)
    (lvl a : Nat) (d : BitVec 64) (tp : TablePerms)
    (hw : (c.walkFrom m va 4 c.startLevel c.tableBase0 {}).2 = .ok (lvl, a, d, tp))
    (f2 : FaultRecord) (af db : Bool) (fa_b : Bool)
    (hfab : fa_b = true → gprTagAlignFault c acc d = true)
    (hfault : let fa : FaultRecord := if fa_b = true then
        { f with statuscode := Fault.Fault_Alignment, level := (lvl : Int) } else
            { f with level := (lvl : Int) }
      ((fa.statuscode == Fault.Fault_None) = true → gprTagPermResult c acc d tp fa f2) ∧
      ((fa.statuscode == Fault.Fault_None) = false → f2 = fa))
    (hflags : descriptorFlagsRel c acc f2 d (af, db)) :
    ∃ o, GprTagEvidence c m acc va o (leafUpdate a d af db) ∧
      match o with
      | .ok pa ats nG gp => f2.statuscode = Fault.Fault_None ∧
          pa = c.outputAddr lvl (c.leafBase lvl d.toNat) d.toNat va ∧
          ats = c.attrs (accessOf acc true) d.toNat ∧
          nG = d.getLsbD 11 ∧ gp = d.getLsbD 50
      | .fault k l => f2.statuscode = k.code ∧ f2.level = (l : Int) ∧ f2.access = f.access := by
  have hle : lvl ≤ 3 := by
    have hb := walkFrom_level_bound c m va 4 c.startLevel c.tableBase0 {} (startLevel_le c)
    rw [hw] at hb; exact hb
  cases hfb : fa_b with
  | true =>
    simp only [hfb, ite_true] at hfault
    have hstatus : f2.statuscode = .Fault_Alignment := by rw [hfault.2 rfl]
    have hdev : (c.attrs (accessOf acc true) d.toNat).device = true := by
      have h1 := hfab hfb
      unfold gprTagAlignFault at h1
      simp only [Bool.and_eq_true] at h1
      exact h1.2
    have hdev_f : (c.attrs (accessOf acc false) d.toNat).device = true := hdev
    have ha : alignFault c acc false d = true := by unfold alignFault; rw [hdev_f]; simp [accessOf, hk]; rfl
    have hpre_f : (c.epd || c.vaOutOfRange (accessOf acc false) va || c.e0pd) = false := hpre
    obtain ⟨_, _, alt, hm, hu, _⟩ := leaf_alt c m acc (.inl hk) false va f hf hpre_f lvl a d tp hw f2 af db
      (by simp only [ha, ite_true]; exact ⟨fun h => by contradiction, hfault.2⟩) hflags
    refine ⟨Translate.Outcome.fault .alignment lvl,
      ⟨fun _ _ _ _ h => (by cases h), fun k l h => (by cases h; exact hle),
       fun lu hlu => ⟨accessOf acc false, alt, hm, hu.trans hlu⟩⟩,
      hstatus, by rw [hfault.2 rfl], by rw [hfault.2 rfl]⟩
  | false =>
    have ha : alignFault c acc true d = false := by simp [alignFault, accessOf, hk]
    simp only [hfb, Bool.false_eq_true, ite_false] at hfault
    have hfn : (({ f with level := (lvl : Int) } : FaultRecord).statuscode == Fault.Fault_None) = true := by
      rw [hf]; rfl
    rcases hfault.1 hfn with hperm | ⟨_, hlv, hacc, hst, _, _⟩
    · obtain ⟨_, _, alt, hm, hu, hout⟩ := leaf_alt c m acc (.inl hk) true va f hf
        hpre lvl a d tp hw f2 af db
        (by simp only [ha, Bool.false_eq_true, ite_false]; exact ⟨fun _ => hperm, hfault.2⟩) hflags
      refine ⟨alt.outcome,
        ⟨fun _ _ _ _ _ => ⟨alt, hm, rfl, hu⟩,
         fun k l h => translate_fault_level_bound c m _ va alt k l hm h,
         fun lu hlu => ⟨accessOf acc true, alt, hm, hu.trans hlu⟩⟩, hout⟩
    · refine ⟨Translate.Outcome.fault .permission lvl,
        ⟨fun _ _ _ _ h => (by cases h), fun k l h => (by cases h; exact hle),
         gpr_perm_fault_update hk hst hpre hw hflags⟩,
        hst, hlv, hacc⟩

private def GprLeafOutTag {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams} (H : L4Hyp s s0 va c wp0 w) (acc : AccessDescriptor) (f : FaultRecord) (t : State)
    (x : S1Tup) (u : State) : Prop :=
  ∃ (lvl a : Nat) (d : BitVec 64) (tp : TablePerms) (p : Permissions) (f2 : FaultRecord) (af db :
      Bool)
    (evs cas : List Event) (fa_b : Bool),
    (c.walkFrom (memOf t) va 4 c.startLevel c.tableBase0 {}).2 = .ok (lvl, a, d, tp) ∧
    ReadsLog (c.walkFrom (memOf t) va 4 c.startLevel c.tableBase0 {}).1 evs ∧
    LeafState (envOf H) lvl d x.2.2.2.2.2.2.2.2 ∧ permRel p tp ∧ x.2.2.2.1 = f2 ∧
    ((fa_b = true → gprTagAlignFault c acc d = true) ∧ (let fa : FaultRecord := if fa_b = true then
        { f with statuscode := Fault.Fault_Alignment, level := (lvl : Int) } else
            { f with level := (lvl : Int) }
     ((fa.statuscode == Fault.Fault_None) = true → gprTagPermResult c acc d tp fa f2) ∧
     ((fa.statuscode == Fault.Fault_None) = false → f2 = fa))) ∧
    descriptorFlagsRel c acc f2 d (af, db) ∧
    FrameUpd c.ee (regsAt acc d t) u (evs ++ cas) (leafUpdate a d af db) ∧
    memAccesses cas = (match leafUpdate a d af db with
      | none => [] | some lu => [(false, lu.addr, 8), (true, lu.addr, 8)])




private theorem gpr_s1loop_tag {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams} (perm : (∀ {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams} (_hyp : L4Hyp s s0 va c wp0 w) (acc : AccessDescriptor) (_scope : GprTagScope s va acc c) (fault : FaultRecord) (ws : TTWState) (p : Permissions) (d : BitVec 64) (t : TablePerms), permRel p t → opRel c p d ws.permissions → (let attrs := c.attrs (accessOf acc true) d.toNat; maRel attrs.mairByte (BitVec.ofNat 2 attrs.sh) ws.memattrs) → RegsRuns (AArch64_S1CheckPermissions fault c.regime ws w acc) s0 (gprTagPermResult c acc d t fault))) (align : (∀ {s s0 : State} {va : BitVec 64} {c : Cfg} {w : S1TTWParams} {acc : AccessDescriptor}, GprTagScope s va acc c → ∀ (d : BitVec 64) (m : MemoryAttributes), (let a := c.attrs (accessOf acc true) d.toNat; maRel a.mairByte (BitVec.ofNat 2 a.sh) m) → RegsRuns (AArch64_S1HasAlignmentFault acc true w.ntlsmd m) s0 (fun b => b = true → gprTagAlignFault c acc d = true))) (H : L4Hyp s s0 va c wp0 w) {acc :
    AccessDescriptor} (I : GprTagScope s va acc c)
    (hpre : (c.epd || c.vaOutOfRange (accessOf acc true) va || c.e0pd) = false)
    (da : AccessDescriptor) (dip : AddressDescriptor) (desc : BitVec 128) (f : FaultRecord) (md nd :
        BitVec 128)
    (b1 b2 : Bool) (ws : TTWState) (hf : f.statuscode = Fault.Fault_None)
    (t : State) (ht : t.regs = s0.regs) (hm : t.mem = s.mem)
    {Pok : AccessDescriptor × AddressDescriptor × BitVec 128 × FaultRecord × BitVec 128 × BitVec 128
        × Bool × Bool ×
      TTWState → State → Prop} {Pth : FaultRecord × AddressDescriptor → State → Prop}
    (Kerr : ∀ (k : FaultKind) (l : Nat) (t' : State) (evs : List Event) (ad : AddressDescriptor),
      (c.walkFrom (memOf t) va 4 c.startLevel c.tableBase0 {}).2 = .error (k, l) → FrameEv t t' evs
          →
      ReadsLog (c.walkFrom (memOf t) va 4 c.startLevel c.tableBase0 {}).1 evs →
      Pth ({ f with statuscode := faultCode k, level := (l : Int) }, ad) t')
    (hTTE : ∀ {s' s0' : State}, L4Hyp s' s0' va c wp0 w → RegsFrameOk (CreateAccDescTTEUpdate acc)
        s0')
    (Kok : ∀ x u, GprLeafOutTag H acc f t x u → Pok x u) :
    RunsE (ArmFull.sailUntilFuelM 1048576 s1_loop0_condition (da, dip, desc, f, md, nd, b1, b2, ws)
      (s1_loop0_body c.regime va true acc w (w.txsz.toNat : Int) (w.txsz.toNat : Int))) t Pok Pth :=
          by
  have hepd : c.epd = false := by simp only [Bool.or_eq_false_iff] at hpre; exact hpre.1.1
  have hd128 : (w.d128 == 1#1) = false := by rw [H.zero.1]; decide
  refine RunsE.untilStep 1048575 ?_
  simp only [s1_loop0_body, Int.lt_irrefl, gt_iff_lt, decide_false, Bool.false_eq_true, ite_false,
      hd128]
  have W := s1walk_runs_cache c w c.regime acc va s0 t (envOf H) permRel
    (fun p tp d p' h hp => permRel_step p p' tp d h hp)
    (mkS1Env H maRel _ (opRel c) (opOk H) acc I.nonsecure ⟨_, by
      simp only [Bool.or_eq_false_iff] at hpre; exact hpre.1.2⟩)
    ht I.nonsecure hepd (startLevel_le c) f hf (walk_present_of_descMem I.descMem hpre t hm)
  refine RunsE.bind (RunsE.bind (RunsE.mono (RunsE.lift W) (fun r t1 hr => RunsE.pure ?_) (fun _ _
      h => h)))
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
    have hn : (({ f with level := (lvl : Int) } : FaultRecord).statuscode != Fault.Fault_None) =
        false := by
      show (f.statuscode != Fault.Fault_None) = false
      rw [hf]; rfl
    rw [hr1]
    simp only [hn, Bool.false_eq_true, ite_false]
    have hg : (ws1.guardedpage == 1#1) = d1.getLsbD 50 := by
        rw [hleaf.gp]; cases d1.getLsbD 50 <;> rfl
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
    have hma := leaf_maRel H acc true d1 ws1.memattrs hleaf.memattrs
    refine RunsE.bind (RunsE.bind (RunsE.lift (Runs.regsRuns (align (w := w) I' d1 ws1.memattrs hma)
        hs1 fun fa_b t1a g1a hfab => ?_)))
    have hfr' : FrameEv (regsAt acc d1 t) t1a evs := by simpa using hfr'.trans g1a.ev
    have hs1 : t1a.regs = S0.regs := g1a.1.trans hs1
    generalize t1a = t1 at hs1 hfr' ⊢
    generalize hfa : (if fa_b = true then
        ({ f with statuscode := Fault.Fault_Alignment, level := (lvl : Int) } : FaultRecord)
      else ({ f with level := (lvl : Int) } : FaultRecord)) = fa
    refine RunsE.bind (RunsE.mono (P := fun f2 t2 => Frame t1 t2 ∧
        ((fa.statuscode == Fault.Fault_None) = true → gprTagPermResult c acc d1 tp fa f2) ∧
        ((fa.statuscode == Fault.Fault_None) = false → f2 = fa))
      (RunsE.ite (fun hok => RunsE.lift (Runs.regsRuns
        (perm H' acc I' fa ws1 p d1 tp hpr hop hma) hs1 fun f2 t2 g2 hp2 =>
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
        (fun hh =>
            RunsE.pure ⟨Frame.refl t2, f2.statuscode == Fault.Fault_None, ?afF, by simp_all⟩))
      (fun af t3 hq3 => ?_) (fun _ _ h => h))
    case afF =>
      simp only [afAllowed]; split <;> simp_all <;> split <;> simp_all
    obtain ⟨g3, afv, haf, hafe⟩ := hq3
    have hs3 : t3.regs = S0.regs := by rw [g3.1, hs2]
    refine RunsE.bind (RunsE.bind (RunsE.lift (Runs.regsRuns (dbAllowed_ok f2 S0) hs3 fun dbv t4 g4
        hdbA => ?_)))
    have hs4 : t4.regs = S0.regs := by rw [g4.1, hs3]
    have kind : ∀ b : Bool, (b && acc.write && !(acc.acctype == AccessType.AccessType_AT ||
        (acc.acctype == AccessType.AccessType_IC || acc.acctype == AccessType.AccessType_DC))) = (b
            && acc.write) := by
      intro b
      rw [I.kind]; cases b <;> cases acc.write <;> rfl
    have hhd : (w.hd == 1#1) = c.hd := by
      have proj := H.proj
      simp only [wpProj, Prod.mk.injEq] at proj
      rw [proj.2.2.2.2.2.2.2.1, H.facts.hd]
    simp only [pure_bind, kind, hhd, H.zero.2.2.1, BitVec.reduceBEq, Bool.false_or]
    refine RunsE.pure ?_
    generalize hdbv : (dbv && c.ha && c.hd && BitVec.setWidth 1 (BitVec.join1 [BitVec.access D 51])
        == 1#1 &&
      acc.write) = db
    have happ : ∀ x y : Bool, (if y = true then
        Sail.BitVec.update (if x = true then Sail.BitVec.update D 10 (Bit 1#1)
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
      refine Kok _ _ ⟨lvl, a, d1, tp, p, f2, af, db, evs, [], fa_b, hw, hlog, hleaf, hpr, rfl,
        ⟨hfab, fun h => hperm h, fun h => hnperm h⟩, ⟨afv, dbv, haf, hdbA, hafe, ?_⟩, ?_, ?_⟩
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
      have hX : applyDescriptorFlags D af db = (updVal d1 af db).setWidth 128 := by
          rw [hlow', apply_setWidth]
      have hF8 : FrameEv (regsAt acc d1 t) t8 evs := by
        have := hfr'.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans (g7.trans g8)))))).ev
        simpa using this
      have hs8 : t8.regs = S0.regs := hF8.1.trans hreg
      have hmo : memOf t8 = memOf t := by unfold memOf; rw [hF8.2.1, hmb]
      obtain ⟨hmem, hrd⟩ := walkFrom_leaf_read c (memOf t) va 4 c.startLevel c.tableBase0 {} lvl a
          d1 tp hw
      have hpres : DescPresent t8 ad1.paddress.address.toNat := by
        have := walk_present_of_descMem I.descMem hpre t hm a hmem
        unfold DescPresent at this ⊢; rw [hF8.2.1, hmb, hra]; exact this
      have hexp : readDesc (memOf t8) (w.ee == 1#1) ad1.paddress.address.toNat =
          Sail.BitVec.extractLsb D 63 0 := by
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
      refine Kok _ _ ⟨lvl, a, d1, tp, p, f2, af, db, evs, [rd, wr], fa_b, hw, hlog, hleaf, hpr, rfl,
        ⟨hfab, fun h => hperm h, fun h => hnperm h⟩, ⟨afv, dbv, haf, hdbA, hafe, ?_⟩, ?_, ?_⟩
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



private theorem gpr_s1loop_epd_tag {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams} (H : L4Hyp s s0 va c wp0 w) {acc : AccessDescriptor} (I : GprTagScope s va acc c)
    (hva : ∃ a, c.vaOutOfRange a va = false) (aligned : Bool) (hepd : c.epd = true)
    (da : AccessDescriptor) (dip : AddressDescriptor) (desc : BitVec 128) (f : FaultRecord) (md nd :
        BitVec 128)
    (b1 b2 : Bool) (ws : TTWState) (t : State) (ht : t.regs = s0.regs)
    {Pok : S1Tup → State → Prop} {Pth : FaultRecord × AddressDescriptor → State → Prop}
    (K : ∀ (ad : AddressDescriptor) (t' : State), Frame t t' →
      Pth ({ f with statuscode := Fault.Fault_Translation, level := 0 }, ad) t') :
    RunsE (ArmFull.sailUntilFuelM 1048576 Loop.StageLoopBodies.s1_loop0_condition (da, dip, desc, f,
        md, nd, b1, b2, ws)
      (Loop.StageLoopBodies.s1_loop0_body c.regime va aligned acc w (w.txsz.toNat : Int)
          (w.txsz.toNat : Int)))
      t Pok Pth := by
  have hd128 : (w.d128 == 1#1) = false := by rw [H.zero.1]; decide
  refine RunsE.untilStep 1048575 ?_
  simp only [Loop.StageLoopBodies.s1_loop0_body, Int.lt_irrefl, gt_iff_lt, decide_false,
      Bool.false_eq_true,
    ite_false, hd128]
  have E := s1walk_epd c w c.regime acc va s0 t (envOf H) permRel
    (mkS1Env H maRel _ (opRel c) (opOk H) acc I.nonsecure hva) ht hepd f
  refine RunsE.bind (RunsE.bind (RunsE.mono (RunsE.lift E) (fun r t1 hr => RunsE.pure ?_) (fun _ _
      h => h)))
  obtain ⟨g1, hr1⟩ := hr
  dsimp only
  rw [hr1]
  simp only [show (Fault.Fault_Translation != Fault.Fault_None) = true from rfl, ite_true]
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun ad t2 g2 => RunsE.throw ?_))
  exact K ad t2 (g1.trans g2)



private def GprS1PostLogged (s : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg)
    (f : FaultRecord) (t : State) (r : FaultRecord × AddressDescriptor) (u : State) : Prop :=
  let R := translate c (memOf s) (accessOf acc true) va
  ∃ o up evs, S1Out s va acc c f o r ∧ FrameUpd c.ee t u evs up ∧
    GprTagEvidence c (memOf s) acc va o up ∧
    memAccesses evs = accessesOf R up ∧
    (∀ lu, up = some lu → lu.addr ∈ R.reads)

private theorem gpr_of_s1Post_logged {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg} {f : FaultRecord} {t u : State} {r : FaultRecord × AddressDescriptor}
    (hk : acc.acctype = .AccessType_GPR) (h : S1Post s va acc true c f t r u) :
    GprS1PostLogged s va acc c f t r u := by
  obtain ⟨alt, ha, evs, ho, hf, hm⟩ := h
  have hlb : leafBase acc (translate c (memOf s) (accessOf acc true) va) t = t := by
    have hnf : (acc.acctype == AccessType.AccessType_IFETCH) = false := by rw [hk]; rfl
    unfold leafBase
    cases (translate c (memOf s) (accessOf acc true) va).leaf with
    | none => rfl
    | some v => simp [regsAt, hnf]
  rw [hlb] at hf
  refine ⟨alt.outcome, alt.update, evs, ho, hf,
    ⟨fun _ _ _ _ _ => ⟨alt, ha, rfl, rfl⟩, fun k l he => translate_fault_level_bound _ _ _ _ _ k l ha he, fun lu hlu => ⟨accessOf acc true, alt, ha, hlu⟩⟩,
    hm, ?_⟩
  intro lu hlu
  exact (updateIsFlags c (memOf s) (accessOf acc true) va alt lu ha hlu).2.1

private theorem s1translate_cache_logged
    {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 : S1TTWParams}
    (F : CfgFacts s va c wp0) (hs0 : s.regs = s0.regs)
    {acc : AccessDescriptor} (I : GprTagScope s va acc c)
    (f : FaultRecord) (hf : f.statuscode = Fault.Fault_None)
    (t : State) (ht : t.regs = s0.regs) (hm : t.mem = s.mem) :
    Runs (AArch64_S1Translate f c.regime va true acc) t (GprS1PostLogged s va acc c f t) := by
  rw [funext (Loop.StageLoopBodies.s1_source f c.regime va true acc)]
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
  rw [txsz_clamp w mn mx h3 h4, H.vaOOR acc true, H.e0pd, I.el0]
  simp only [beq_self_eq_true, Bool.true_and]
  have G13 : Frame t t13 := G8.trans (g9.trans (g10.trans (g11.trans (g12.trans g13))))
  by_cases hv : c.vaOutOfRange (accessOf acc true) va = true
  · simp only [hv, ite_true]
    refine RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun ad t14 g14 => RunsE.pure ?_)
    apply gpr_of_s1Post_logged I.kind
    exact S1Post.early (by simp [hv]) (G13.trans g14) _ rfl rfl rfl rfl rfl
  simp only [hv, Bool.false_eq_true, ite_false]
  by_cases he : c.e0pd = true
  · simp only [he, ite_true]
    refine RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun ad t14 g14 => RunsE.pure ?_)
    apply gpr_of_s1Post_logged I.kind
    exact S1Post.early (by simp [he]) (G13.trans g14) _ rfl rfl rfl rfl rfl
  simp only [he, Bool.false_eq_true, ite_false]
  have htme : ∀ u : State, HaveTME () u = .ok (featureAt u.regs .FEAT_TME) u := fun u => by
    unfold HaveTME; exact Exception.isFeatureImplemented_run _ _
  have hsve : ∀ u : State, HaveSVE () u = .ok (featureAt u.regs .FEAT_SVE) u := fun u => by
    unfold HaveSVE; exact Exception.isFeatureImplemented_run _ _
  obtain ⟨htr, hnf, hff, -⟩ := I.plain
  refine RunsE.bind (RunsE.bind (RunsE.lift ⟨_, t13, htme t13, ?_⟩))
  dsimp only
  simp only [pure_bind, htr, Bool.and_false]
  refine RunsE.pure ?_
  simp only [Bool.false_eq_true, ite_false]
  refine RunsE.bind (RunsE.bind (RunsE.lift ⟨_, t13, hsve t13, ?_⟩))
  dsimp only
  simp only [hnf, hff, Bool.false_and, Bool.and_false, Bool.or_false]
  refine RunsE.pure ?_
  simp only [Bool.false_eq_true, ite_false]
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
      (g19.trans (g20.trans (g21.trans (g22.trans g23)))))))))
  have hsL : t23.regs = s0.regs := by rw [GL.1, ht]
  have hmL : t23.mem = s.mem := by rw [GL.2.1, hm]
  have hmo : memOf t23 = memOf s := by unfold memOf; rw [hmL]
  rw [s1_body_clamp c.regime va true acc w mn mx h3 h4]
  have hvf : c.vaOutOfRange (accessOf acc true) va = false := Bool.eq_false_iff.mpr hv
  have hef : c.e0pd = false := Bool.eq_false_iff.mpr he
  by_cases hepd : c.epd = true
  · refine RunsE.bind (gpr_s1loop_epd_tag H I ⟨_, hvf⟩ true hepd _ _ _ _ _ _ _ _ _ t23 hsL
      fun ad t' g => ?_)
    apply gpr_of_s1Post_logged I.kind
    exact S1Post.early (by simp [hepd]) (GL.trans g) _ rfl rfl rfl rfl rfl
  have hepf : c.epd = false := Bool.eq_false_iff.mpr hepd
  have hpre : (c.epd || c.vaOutOfRange (accessOf acc true) va || c.e0pd) = false := by
    simp [hepf, hvf, hef]
  refine RunsE.bind (gpr_s1loop_tag (fun hyp acc scope fault ws p d tab r1 r2 a => gpr_checkPerms_tag hyp acc scope fault ws p d tab r1 r2 a) (fun scope d m attrs => gpr_alignment_tag scope d m attrs) H I hpre _ _ _ _ _ _ _ _ _
    (by exact hf) t23 hsL hmL ?_ (fun H' => accTTE_ok H' acc) ?_)
  · intro k l t' evs ad hw hfe hl
    rw [hmo] at hw hl
    apply gpr_of_s1Post_logged I.kind
    exact S1Post.walkErr hpre hw (by simpa using GL.ev.trans hfe) hl _
      (faultCode_eq k) rfl rfl rfl rfl
  · intro x u hx
    obtain ⟨lvl, a, d, tp, p, f2, af, db, evs, cas, fa_b, hw, hlog, hleaf, hpr, hf2, ⟨hfab, hfault⟩, hflags, hfu,
        hcas⟩ := hx
    rw [hmo] at hw hlog
    obtain ⟨da', ipa', dsc', f2', md', nd', a64', al2', ws'⟩ := x
    simp only at hf2 hleaf
    subst hf2
    have hsu : u.regs = (regsAt acc d s0).regs := hfu.1.trans (regsAt_regs hsL)
    have E : S1Env (envOf H) acc va permRel :=
      mkS1Env H maRel _ (opRel c) (opOk H) acc I.nonsecure ⟨_, hvf⟩
    have prem : f2'.statuscode = Fault.Fault_None →
        (lvl = 3 ∨ c.blockOK lvl = true) ∧ ws'.level = (lvl : Int) ∧
        ws'.baseaddress.address.toNat = c.leafBase lvl d.toNat ∧
        ws'.baseaddress.paspace = PASpace.PAS_NonSecure ∧
        (ws'.contiguous == 1#1) = c.contiguous lvl d.toNat ∧
        (let attrs := c.attrs (accessOf acc true) d.toNat
         maRel attrs.mairByte (BitVec.ofNat 2 attrs.sh) ws'.memattrs) := fun _ =>
      ⟨hleaf.leaf, hleaf.level, hleaf.base, hleaf.pas, by
          rw [hleaf.contiguous]; exact E.cbVal d lvl,
        leaf_maRel H acc true d ws'.memattrs hleaf.memattrs⟩
    refine RunsE.mono (dc_s1Tail_ok (H.regsAt acc d) acc I.plain.2.2.2.1 true lvl d ws' da' ipa'
        dsc' f2' md' nd' a64' al2' prem u hsu)
      (fun r u' hr => ?_) (fun _ _ h => h.elim)
    obtain ⟨g', hr1, hrA⟩ := hr
    obtain ⟨o, evidence, hout⟩ :=
      gpr_leaf_alt_tag c (memOf s) acc I.kind va _ (by exact hf) hpre lvl a d tp hw f2' af db
        fa_b hfab hfault hflags
    have hreads : (translate c (memOf s) (accessOf acc true) va).reads =
        (c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {}).1 :=
      translate_reads c (memOf s) (accessOf acc true) va (by rw [hpre]; decide)
    refine ⟨o, leafUpdate a d af db, [] ++ (evs ++ cas), ?_, ?_, evidence, ?_, ?_⟩
    · cases o with
      | ok pa ats nG gp =>
        obtain ⟨hs2, hpa, hat, hng, hgp⟩ := hout
        simp only [S1Out]
        refine ⟨by rw [hr1]; exact hs2, ?_⟩
        subst hpa hat hng hgp
        exact (Agrees_regsAt acc d s va c _ _).1 (hrA hs2)
      | fault k l =>
        obtain ⟨h1, h2, h3⟩ := hout
        simp only [S1Out]
        rw [hr1]
        have fields : f2'.secondstage = false ∧ f2'.gpcf.gpf = f.gpcf.gpf := by
          dsimp only at hfault
          by_cases alignedFault : fa_b = true
          · rw [ite_eq_left alignedFault] at hfault
            have sourceEq := hfault.2 (by rfl)
            rw [sourceEq]
            exact ⟨rfl, rfl⟩
          · rw [ite_eq_right alignedFault] at hfault
            have hp := hfault.1 (by change (f.statuscode == Fault.Fault_None) = true; rw [hf]; rfl)
            rcases hp with hp | ⟨_, _, _, _, hss, hgpf⟩
            · exact ⟨hp.2.2.1, hp.2.2.2.1⟩
            · exact ⟨hss, hgpf⟩
        exact ⟨h1, h2, h3, fields.1, fields.2⟩
    · have fr := ((GL.ev.regsAt acc d).then_upd hfu).then_frame g'
      simpa only [regsAt, (show (acc.acctype == AccessType.AccessType_IFETCH) = false by rw [I.kind]; rfl), Bool.false_eq_true, ite_false] using fr
    · rw [List.nil_append, memAccesses_append, ReadsLog.mem _ _ hlog, hcas, ← hreads]
      cases leafUpdate a d af db <;> rfl
    · intro lu hlu
      rw [hreads, (leafUpdate_bits hlu).1]
      exact (walkFrom_leaf_read c (memOf s) va 4 c.startLevel c.tableBase0 {} lvl a d tp hw).1

private theorem fullTranslate_cache_logged
    {s : State} {va : BitVec 64} {c : Cfg} {wp0 : S1TTWParams} (F : CfgFacts s va c wp0)
    {acc : AccessDescriptor} (I : GprTagScope s va acc c)
    (t : State) (ht : t.regs = s.regs) (hm : t.mem = s.mem) :
    Runs (AArch64_FullTranslate va acc true) t (fun ad u =>
      let R := translate c (memOf s) (accessOf acc true) va
      ∃ o up evs, FullOut s va acc c o ad ∧ FrameUpd c.ee t u evs up ∧
        GprTagEvidence c (memOf s) acc va o up ∧
        memAccesses evs = accessesOf R up ∧
        (∀ lu, up = some lu → lu.addr ∈ R.reads)) := by
  have hreg : EvalTo (TranslationRegime acc.el) s c.regime := by
    rw [I.el0]; exact EvalTo.ofDetH (regime0_det s) F.regime rfl
  obtain ⟨e, he, hne⟩ := F.el2
  have hel2 : EvalTo (EL2Enabled ()) s e := EvalTo.ofDetH (el2Enabled_det _) he rfl
  unfold AArch64_FullTranslate
  refine Runs.bind (Runs.frameOk (by frame_tac2) fun _ t1 f1 => ?_)
  refine Runs.bind (Runs.evalTo hreg (f1.1.trans ht) fun t2 f2 => ?_)
  refine Runs.bind (Runs.regsQ (noFault1_fields_q acc s) (f2.1.trans (f1.1.trans ht))
    fun f t3 f3 hf => ?_)
  refine Runs.bind (Runs.frameOk (by frame_tac2) fun _ t4 f4 => ?_)
  have f14 : Frame t t4 := f1.trans (f2.trans (f3.trans f4))
  refine Runs.bind (Runs.mono
    (s1translate_cache_logged F rfl I f hf.1 t4 (f14.1.trans ht) (f14.2.1.trans hm))
    fun r u hp => ?_)
  obtain ⟨o, up, evs, hout, hupd, hacc, hmemEv, haddr⟩ := hp
  obtain ⟨fault, ipa⟩ := r
  have hupd' : FrameUpd c.ee t u ([] ++ evs) up :=
    FrameEv.then_upd (Frame.ev f14) hupd
  rw [List.nil_append] at hupd'
  have hu : u.regs = s.regs := hupd'.1.trans ht
  cases o with
  | ok pa a nG gp =>
    simp only [S1Out] at hout
    obtain ⟨hn, hag⟩ := hout
    have hfin : ∀ u', Frame u u' → (∃ o up evs, FullOut s va acc c o ipa ∧
        FrameUpd c.ee t u' evs up ∧ GprTagEvidence c (memOf s) acc va o up ∧
        memAccesses evs = accessesOf (translate c (memOf s) (accessOf acc true) va) up ∧
        (∀ lu, up = some lu → lu.addr ∈ (translate c (memOf s) (accessOf acc true) va).reads)) :=
      fun u' g =>
      ⟨.ok pa a nG gp, up, evs, ⟨hag.2.1, hag.2.2.1, hag.2.2.2.1, hag.2.2.2.2⟩,
        hupd'.then_frame g, hacc, hmemEv, haddr⟩
    have hn' : (fault.statuscode != Fault.Fault_None) = false := by
      rw [hn]; rfl
    simp only [hn', Bool.false_eq_true, ↓reduceIte]
    refine Runs.bind (Runs.evalTo hel2 hu fun u1 g1 => ?_)
    refine Runs.bind (Runs.assert (by rw [I.nonsecure]; rfl) ?_)
    rcases regime_v1_cases F.v1 with hr | hr
    · rw [hr]
      refine Runs.bind (Runs.pure ?_)
      exact Runs.pure (hfin u1 g1)
    · rw [hr]
      have he0 : e = false := by rw [hr] at hne; simpa [isEL10] using hne
      refine Runs.bind (Runs.evalTo hel2 (g1.1.trans hu) fun u2 g2 => ?_)
      rw [he0]
      exact Runs.pure (hfin u2 (g1.trans g2))
  | fault k l =>
    simp only [S1Out] at hout
    obtain ⟨hk, hl, ha, stage, gpc⟩ := hout
    have hne' : (fault.statuscode != Fault.Fault_None) = true := by rw [hk]; cases k <;> rfl
    simp only [hne', ↓reduceIte]
    exact Runs.regsQ (createFaulty_q va fault _) hu fun ad u2 f5 had =>
      ⟨.fault k l, up, evs,
        ⟨had ▸ hk, had ▸ hl, had ▸ (ha.trans hf.2.1), had ▸ stage, had ▸ (gpc.trans hf.2.2.2)⟩,
        hupd'.then_frame f5, hacc, hmemEv, haddr⟩

private theorem memAccesses_wrap_translation (tsi : TranslationStartInfo) (tei : AddressDescriptor)
    (evs : List Event) :
    memAccesses (([Event.translationStart tsi] ++ evs) ++ [Event.translationEnd tei]) =
      memAccesses evs := by
  simp [memAccesses]

private theorem extract_events_of_append {s u : State} {evs : List Event}
    (h : u.events.toList = s.events.toList ++ evs) :
    (u.events.extract s.events.size u.events.size).toList = evs := by
  rw [Array.toList_extract, h]
  have hs : s.events.size = s.events.toList.length := rfl
  have hu : u.events.size = (s.events.toList ++ evs).length := by
    rw [← Array.length_toList, h]
  rw [hs, hu, List.extract_eq_take_drop, List.length_append,
    Nat.add_sub_cancel_left, List.drop_left, List.take_length]

/-- **D1167 `CacheWalkUpdate` (Row 182)**: extract the exact memory change of the real
`AArch64_TranslateAddress` cache walk under `GprTagScope` into at most one optional `LeafUpdate`
(`u.mem = applyUpdate c.ee s.mem up`) directly from `GprTagScope` (with no `S3DcTranslate.Facts`
assumption), showing that the appended event delta `evs` logs the exact walk descriptor reads and
optional descriptor CAS read+write (`memAccesses evs = accessesOf R up`), and when `up = some lu`,
`lu.addr` lies in `R.reads` and both `(false, lu.addr, 8)` and `(true, lu.addr, 8)` appear in
`memAccesses evs`. -/
public theorem gpr_tag_translate_logged {s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} (I : GprTagScope s va acc c) (size : Int) :
    let R := translate c (memOf s) (accessOf acc true) va
    ∃ ad u, AArch64_TranslateAddress va acc true size s = .ok ad u ∧
      ∃ o up evs, Agrees s va acc c o ad ∧ u.regs = s.regs ∧
        u.mem = applyUpdate c.ee s.mem up ∧ u.tags = s.tags ∧
        u.events.toList = s.events.toList ++ evs ∧
        (u.events.extract s.events.size u.events.size).toList = evs ∧
        memAccesses evs = accessesOf R up ∧
        GprTagEvidence c (memOf s) acc va o up ∧
        (∀ lu, up = some lu →
          lu.addr ∈ R.reads ∧
          (false, lu.addr, 8) ∈ memAccesses evs ∧
          (true, lu.addr, 8) ∈ memAccesses evs) := by
  obtain ⟨wp0, F⟩ := cfgAt_facts I.cfg
  have hcss : RegsFrameOk (CurrentSecurityState ()) s :=
    RegsFrameOk.ofEvalTo (EvalTo.ofDetH (css_det s) I.curSS rfl)
  have hreg : EvalTo (TranslationRegime acc.el) s c.regime := by
    rw [I.el0]; exact EvalTo.ofDetH (regime0_det s) F.regime rfl
  have hnv : (acc.acctype == AccessType.AccessType_NV2) = false := by
    rw [I.kind]; rfl
  have hb : (acc.acctype == AccessType.AccessType_IFETCH) = false := by
    rw [I.kind]; rfl
  have hrme : EvalTo (HaveRME ()) s false := EvalTo.ofDetH (rme_det _) F.rme rfl
  obtain ⟨⟨g, hg, hgq⟩, hh⟩ := I.debugQuiet
  have hgE := EvalTo.ofDetH (gde_det _) hg rfl
  have hhE := EvalTo.ofDetH (halt_det _) hh rfl
  have hRun : Runs (AArch64_TranslateAddress va acc true size) s (fun ad u =>
      let R := translate c (memOf s) (accessOf acc true) va
      ∃ o up evs, Agrees s va acc c o ad ∧ FrameUpd c.ee s u evs up ∧
        memAccesses evs = accessesOf R up ∧
        GprTagEvidence c (memOf s) acc va o up ∧
        (∀ lu, up = some lu → lu.addr ∈ R.reads)) := by
    unfold AArch64_TranslateAddress
    refine Runs.bind (Runs.evalTo (EvalTo.readPure _ _) rfl fun t1 f1 => ?_)
    simp only [I.noSPE, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine Runs.bind (Runs.evalTo hreg f1.1 fun t2 f2 => ?_)
    refine Runs.bind (Runs.regsFrameOk (startInfo_ok s hcss c.regime F.v1 _ _ _ _)
      (f2.1.trans f1.1) fun tsi t3 f3 => ?_)
    refine Runs.bind (Runs.startT tsi fun t4 e4 => ?_)
    have e14 : FrameEv s t4 [Event.translationStart tsi] := by
      simpa only [List.nil_append] using (Frame.ev (f1.trans (f2.trans f3))).trans e4
    refine Runs.bind (Runs.mono (fullTranslate_cache_logged F I t4 e14.1 e14.2.1)
      fun r u hp => ?_)
    obtain ⟨o, up, evs, hout, hupd, hacc, hmemEv, haddr⟩ := hp
    have hupd' : FrameUpd c.ee s u ([Event.translationStart tsi] ++ evs) up :=
      FrameEv.then_upd e14 hupd
    have hu : u.regs = s.regs := hupd'.1
    cases o with
    | ok pa a nG gp =>
      simp only [FullOut] at hout
      obtain ⟨hn, hpa, hsp, hat⟩ := hout
      have hnf : IsFault r = false := by simp only [IsFault, hn]; rfl
      have hc1 : (!IsFault r && acc.acctype != AccessType.AccessType_IFETCH) = true := by
        simp only [hnf, bne, hb]; rfl
      simp only [hc1, ↓reduceIte]
      refine Runs.bind (Runs.bind (Runs.regsQ (checkDebug_q va acc size hnv hgE hgq hhE) hu
        fun fd u1 g1 hfd => Runs.pure ?_))
      refine Runs.bind (Runs.bind (Runs.evalTo hrme (g1.1.trans hu) fun u2 g2 => ?_))
      simp only [Bool.false_and, pure_bind, Bool.false_eq_true, ↓reduceIte]
      refine Runs.pure ?_
      simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, hb, Bool.and_false]
      refine Runs.bind (Runs.evalTo (EvalTo.readPure _ _) (g2.1.trans (g1.1.trans hu))
        fun u3 g3 => ?_)
      simp only [I.noSPE, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine Runs.bind (Runs.endT _ fun u4 e4 => Runs.pure ?_)
      refine ⟨.ok pa a nG gp, up, _, ⟨zeroExtend_self va, hfd.1, hpa, hsp, hat⟩,
        (hupd'.then_frame (g1.trans (g2.trans g3))).then_ev e4, ?_, hacc, haddr⟩
      rw [memAccesses_wrap_translation]; exact hmemEv
    | fault k l =>
      simp only [FullOut] at hout
      obtain ⟨hk', hl, ha, stage, gpc⟩ := hout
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
      simp only [I.noSPE, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine Runs.bind (Runs.endT _ fun u4 e4 => Runs.pure ?_)
      refine ⟨.fault k l, up, _, ⟨zeroExtend_self va, hk', hl, ha⟩,
        (hupd'.then_frame (g2.trans g3)).then_ev e4, ?_, hacc, haddr⟩
      rw [memAccesses_wrap_translation]; exact hmemEv
  obtain ⟨ad, u, hrun, o, up, evs, hAg, hupd, hmemEv, hEv, haddr⟩ := hRun
  refine ⟨ad, u, hrun, o, up, evs, hAg, hupd.1, hupd.2.1, hupd.2.2.2.2.2.2,
    hupd.2.2.1, extract_events_of_append hupd.2.2.1, hmemEv, hEv, ?_⟩
  intro lu hlu
  refine ⟨haddr lu hlu, ?_, ?_⟩
  · rw [hmemEv, hlu]; simp [accessesOf]
  · rw [hmemEv, hlu]; simp [accessesOf]


end IsaWitness.ModelIface.Arch.Origins.GprTag
