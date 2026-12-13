/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Defs.L2.Perms
public import IsaWitness.ModelIface.Arch.Translate.Defs.L2.Perms
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4.OP
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4.MA
public import IsaWitness.ModelIface.Arch.Translate.Internal.Assemble

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

omit hMF in
def directEl0 (p : Permissions) : Perms :=
  let ap := (Sail.BitVec.extractLsb p.ap 2 1).toNat
  let table := p.ap_table.toNat
  { r := (ap == 1 || ap == 3) && !(table == 1 || table == 3)
    w := ap == 1 && table == 0
    x := !(p.uxn == 1#1 || p.uxn_table == 1#1) }

theorem finishWxN (wxn w x : Bool) :
    (if wxn && w && x then false else x) = (x && !(wxn && w)) := by
  cases x <;> cases w <;> cases wxn <;> rfl

theorem perms_from_leaf {c : Cfg} {p q : Permissions} {d : BitVec 64} {t : TablePerms}
    (old : permRel p t) (leaf : opRel c p d q) :
    let base := directEl0 q
    c.el0Perms t d.toNat = { base with x := base.x && !(c.wxn && base.w) } := by
  have ap := opRel_effectiveAP leaf
  have restrict : q.ap_table = p.ap_table ∧ q.uxn_table = p.uxn_table ∧
      (q.uxn == 1#1) = d.getLsbD 54 := by
    unfold opRel at leaf
    cases db : c.dbmWritable d.toNat <;>
      rw [db] at leaf <;>
      refine ⟨leaf.2.2.2.1, leaf.2.2.2.2.1, ?_⟩ <;>
      have bit : q.uxn = BitVec.ofBool (d.getLsbD 54) := leaf.2.1 <;>
      rw [bit] <;> cases d.getLsbD 54 <;> rfl
  obtain ⟨tab, uxnT, uxn⟩ := restrict
  unfold directEl0 Cfg.el0Perms
  simp only [ap, tab, old.1, uxnT, old.2.1, uxn, BitVec.testBit_toNat]
  rw [finishWxN]

private theorem twoBitCases (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  revert x
  decide

theorem noExecutePermission (uxn table : BitVec 1) :
    ~~~(uxn ||| table) = BitVec.ofBool (!(uxn == 1#1 || table == 1#1)) := by
  revert uxn table
  decide

-- The direct-permission phase leaves WxN to ComputePermissions. On Non-secure
-- EL0 accesses neither EPAN arm modifies the unprivileged execute permission.
omit hMF in
def directPermRel (p : Permissions) (wxn : BitVec 1) (out : S1AccessControls) : Prop :=
  out.r = BitVec.ofBool (directEl0 p).r ∧ out.w = BitVec.ofBool (directEl0 p).w ∧
  out.x = BitVec.ofBool (directEl0 p).x ∧ out.wxn = (wxn &&& out.w &&& out.x) ∧
  out.overlay = true

set_option maxRecDepth 8192 in
theorem sfPolicy (s : State) :
    __IMPDEF_boolean "SCR_EL3.SIF affects EPAN" s = .ok false s := rfl

set_option maxRecDepth 8192 in
theorem realmPolicy (s : State) :
    __IMPDEF_boolean "Realm EL2&0 regime affects EPAN" s = .ok false s := rfl

theorem direct_source (regime : Regime) (w : S1TTWParams) (ws : TTWState)
    (acc : AccessDescriptor) (s0 : State) (unp : HasUnprivileged regime = true)
    (el0 : acc.el = EL0) (ns : acc.ss = SecurityState.SS_NonSecure) :
    RegsRuns (AArch64_S1DirectBasePermissions regime ws w acc) s0
      (directPermRel ws.permissions w.wxn) := by
  intro s _
  change Runs _ s (fun p t => Frame s t ∧ directPermRel _ _ p)
  unfold AArch64_S1DirectBasePermissions
  refine Runs.bind (Runs.frameOk (by frame2_tac) fun _ t1 f1 => ?_)
  refine Runs.bind (Runs.frameOk (by frame2_tac) fun _ t2 f2 => ?_)
  refine Runs.bind (Runs.frameOk (by frame2_tac) fun _ t3 f3 => ?_)
  refine Runs.bind (Runs.frameOk (by frame2_tac) fun _ t4 f4 => ?_)
  refine Runs.bind (Runs.frameOk (by frame2_tac) fun _ t5 f5 => ?_)
  refine Runs.bind (Runs.frameOk (by frame2_tac) fun _ t6 f6 => ?_)
  refine Runs.bind (Runs.frameOk (by frame2_tac) fun _ t7 f7 => ?_)
  refine Runs.bind (Runs.frameOk (by frame2_tac) fun _ t8 f8 => ?_)
  refine Runs.bind (Runs.frameOk (by frame2_tac) fun _ t9 f9 => ?_)
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun _ t10 f10 =>
    Runs.quiet (by unfold undefined_S1AccessControls; quiet_tac) fun base => ?_))
  have frame := f1.trans (f2.trans (f3.trans (f4.trans (f5.trans (f6.trans (f7.trans (f8.trans
    (f9.trans f10))))))))
  have hh : HavePANExt () t10 = .ok (featureAt t10.regs .FEAT_PAN) t10 := by
    rw [HavePANExt, feature_run]
  have e0 : (acc.el == EL0) = true := by rw [el0]; rfl
  have nsS : (acc.ss == SecurityState.SS_Secure) = false := by rw [ns]; rfl
  have nsR : (acc.ss == SecurityState.SS_Root) = false := by rw [ns]; rfl
  have nsRealm : (acc.ss == SecurityState.SS_Realm) = false := by rw [ns]; rfl
  have apWidth : BitVec.setWidth 2 (Sail.BitVec.extractLsb ws.permissions.ap 2 1) =
      Sail.BitVec.extractLsb ws.permissions.ap 2 1 := rfl
  simp only [unp, ite_true, e0, nsS, nsR, nsRealm, Bool.false_and, Bool.false_eq_true, ite_false,
      apWidth]
  let p := directEl0 ws.permissions
  let out : S1AccessControls := { base with
    r := BitVec.ofBool p.r
    w := BitVec.ofBool p.w
    x := BitVec.ofBool p.x
    wxn := w.wxn &&& BitVec.ofBool p.w &&& BitVec.ofBool p.x
    gcs := 0#1
    overlay := true }
  refine ⟨out, t10, ?_, frame, rfl, rfl, rfl, rfl, rfl⟩
  rcases twoBitCases (Sail.BitVec.extractLsb ws.permissions.ap 2 1) with ap | ap | ap | ap <;>
    rcases twoBitCases ws.permissions.ap_table with apt | apt | apt | apt
  all_goals
    simp only [out, p, ap, apt, hh, bind, EStateM.bind, pure, EStateM.pure,
      directEl0, noExecutePermission]
  all_goals
    by_cases pan : (featureAt t10.regs .FEAT_PAN && acc.pan &&
        !(regime == Regime.Regime_EL10 && w.nv1 == 1#1)) = true <;>
      simp only [pan, ite_true, ite_false, EStateM.bind, EStateM.pure,
        sfPolicy, realmPolicy, PreSail.readReg_apply, Bool.false_and, Bool.false_eq_true] <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem e0po_det (regime : Regime) (nv : BitVec 1) (s0 : State)
    (valid : isV1Regime regime = true) :
    DetH (AArch64_S1E0POEnabled regime nv) (AArch64_S1E0POEnabled regime nv) s0 Eq := by
  cases regime <;> simp only [isV1Regime, Bool.false_eq_true] at valid
  all_goals
    unfold AArch64_S1E0POEnabled
    det_tac

theorem e0po_off {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams}
    (hyp : L4Hyp s s0 va c wp0 w) : EvalTo (AArch64_S1E0POEnabled c.regime w.nv1) s0 false := by
  have observed : runVal (AArch64_S1E0POEnabled c.regime w.nv1) s = some false := by
    have choices : ∀ x : BitVec 1, x = 0#1 ∨ x = 1#1 := by decide
    rcases choices w.nv1 with h | h
    · rw [h]; exact hyp.facts.poe.1
    · rw [h]; exact hyp.facts.poe.2
  exact EvalTo.ofDetH (e0po_det c.regime w.nv1 s0 hyp.facts.v1) observed hyp.regs

theorem wxnBit (wxn : BitVec 1) (w x : Bool) :
    (if (wxn &&& BitVec.ofBool w &&& BitVec.ofBool x) == 1#1 then 0#1 else BitVec.ofBool x) =
      BitVec.ofBool (x && !((wxn == 1#1) && w)) := by
  revert wxn w x
  decide

omit hMF in
def finalPermRel (expect : Perms) (out : S1AccessControls) : Prop :=
  out.r = BitVec.ofBool expect.r ∧ out.w = BitVec.ofBool expect.w ∧
  out.x = BitVec.ofBool expect.x ∧ out.overlay = false

theorem compute_source {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams}
    (hyp : L4Hyp s s0 va c wp0 w) (ws : TTWState) (acc : AccessDescriptor)
    (el0 : acc.el = EL0) (ns : acc.ss = SecurityState.SS_NonSecure) :
    let p := directEl0 ws.permissions
    RegsRuns (AArch64_S1ComputePermissions c.regime ws w acc) s0
      (finalPermRel { p with x := p.x && !(c.wxn && p.w) }) := by
  dsimp only
  intro t ht
  change Runs _ t (fun p u => Frame t u ∧ finalPermRel _ p)
  have po := e0po_off hyp
  have hv1 := hyp.facts.v1
  have unp : HasUnprivileged c.regime = true := by
    cases hg : c.regime <;> simp [hg, isV1Regime] at hv1 <;> rfl
  have proj := hyp.proj
  simp only [wpProj, Prod.mk.injEq] at proj
  obtain ⟨_, _, _, _, _, _, _, _, wxn, _⟩ := proj
  have wxnAt : (w.wxn == 1#1) = c.wxn := by rw [wxn, hyp.facts.wxn]
  have pie := hyp.zero.2.2.1
  have e0 : (acc.el == EL0) = true := by rw [el0]; rfl
  unfold AArch64_S1ComputePermissions
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun _ t1 f1 =>
    Runs.quiet (by unfold undefined_S1AccessControls; quiet_tac) fun _ => ?_))
  refine Runs.bind (Runs.bind (Runs.occLabel _ fun _ t2 f2 =>
    Runs.quiet (by unfold undefined_S1AccessControls; quiet_tac) fun _ => ?_))
  have front := f1.trans f2
  simp only [pie, BitVec.reduceBEq, Bool.false_eq_true, ite_false, e0, ite_true]
  refine Runs.bind (Runs.regsRuns (direct_source c.regime w ws acc s0 unp el0 ns)
    (front.1.trans ht) fun p t3 f3 facts => ?_)
  obtain ⟨t4, observed, f4⟩ := po t3 ((front.trans f3).1.trans ht)
  refine Runs.bind (Runs.bind ⟨false, t4, observed, ?_⟩)
  refine Runs.pure ?_
  simp only [Bool.not_false, ite_true]
  refine Runs.pure ?_
  refine ⟨front.trans (f3.trans f4), ?_⟩
  obtain ⟨pr, pw, px, pxn, over⟩ := facts
  unfold finalPermRel
  dsimp only
  simp only [Bool.false_and, Bool.false_eq_true, ite_false]
  rw [pxn, pw, px]
  simp only [apply_ite, ite_self, wxnBit, wxnAt, pr, true_and]

theorem highNibble (a : BitVec 8) :
    (a.extractLsb' 4 4).toNat = a.toNat >>> 4 := by
  change (Sail.BitVec.extractLsb a 7 4).toNat = _
  rw [sextract_toNat, Nat.shiftRight_eq_div_pow]
  apply Nat.mod_eq_of_lt
  apply Nat.div_lt_of_lt_mul
  exact a.isLt

theorem maRel_device {a : BitVec 8} {sh : BitVec 2} {m : MemoryAttributes} (h : maRel a sh m) :
    (m.memtype == MemType.MemType_Device) = (a.toNat >>> 4 == 0) := by
  have decoded := h.2.2.2
  change (if a.extractLsb' 4 4 = 0#4 then _ else _) at decoded
  have hclass : (a.extractLsb' 4 4 = 0#4) ↔ (a.toNat >>> 4 = 0) := by
    rw [BitVec.toNat_eq, highNibble]
    rfl
  by_cases hd : a.extractLsb' 4 4 = 0#4
  · rw [ite_eq_left hd] at decoded
    rw [decoded.1, hclass.mp hd]
    rfl
  · rw [ite_eq_right hd] at decoded
    have normal : m.memtype = .MemType_Normal := decoded.1
    rw [normal, beq_eq_false_iff_ne.mpr (fun h => hd (hclass.mpr h))]
    rfl

theorem instrDeviceFrame :
    FrameOk (ConstrainUnpredictable Unpredictable.Unpredictable_INSTRDEVICE) := by
  unfold ConstrainUnpredictable
  change FrameOk (C47PickINSTRDEVICE ())
  unfold C47PickINSTRDEVICE
  refine FrameOk.bind (FrameOk.bind (FrameOk.occ _) fun label => FrameOk.map _ ?_) fun _ => ?_
  · apply FrameOk.ofQuiet
    unfold undefined_range_at
    exact Quiet.bind (Quiet.chooseAt _ _) fun _ => Quiet.pure _
  · exact FrameOk.ofQuiet (Quiet.pure _)

theorem instrDevice_check : FrameOk
    (do
      let choice ← ConstrainUnpredictable Unpredictable.Unpredictable_INSTRDEVICE
      pure (choice == Constraint.Constraint_FAULT) : SailM Bool) :=
  FrameOk.bind instrDeviceFrame fun _ => FrameOk.ofQuiet (Quiet.pure _)

theorem fetchPermissionResult (c : Cfg) (a : Access) (d : BitVec 64) (t : TablePerms)
    (input : FaultRecord) (choose : Bool) (fetch : a.fetch = true)
    (deviceIfChosen : choose = true → (c.attrs a d.toNat).device = true) :
    permissionResult c a d t input
      (if choose then { input with statuscode := Fault.Fault_Permission }
       else if !(c.el0Perms t d.toNat).x then { input with statuscode := Fault.Fault_Permission }
       else input) := by
  cases pc : (c.el0Perms t d.toNat).x
  · cases opt : choose <;> simp [permissionResult, fetch, pc]
  · cases opt : choose
    · simp [permissionResult, fetch, pc]
    · simp [permissionResult, fetch, pc, deviceIfChosen opt]

theorem zeroOfBool (b : Bool) : (BitVec.ofBool b == 0#1) = !b := by
  cases b <;> rfl

theorem checkPerms_ok : StCheckPerms := by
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
  have noTags := scope.plain.2.2.2.2.1
  rcases scope.kind with data | fetch | data
  · have which : (acc.acctype == AccessType.AccessType_IFETCH) = false := by rw [data]; rfl
    have whichDC : (acc.acctype == AccessType.AccessType_DC) = false := by rw [data]; rfl
    have whichIC : (acc.acctype == AccessType.AccessType_IC) = false := by rw [data]; rfl
    have whichGCS : (acc.acctype == AccessType.AccessType_GCS) = false := by rw [data]; rfl
    have gcsRun : HaveGCS () s2 = .ok (featureAt s2.regs .FEAT_GCS) s2 := by
        rw [HaveGCS, feature_run]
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
      exact Runs.pure (Runs.pure ⟨frame, fetchPermissionResult c a d tab fault false afetch (fun
          h => Bool.noConfusion h)⟩)
  · have which : (acc.acctype == AccessType.AccessType_IFETCH) = false := by rw [data]; rfl
    have whichDC : (acc.acctype == AccessType.AccessType_DC) = false := by rw [data]; rfl
    have whichIC : (acc.acctype == AccessType.AccessType_IC) = false := by rw [data]; rfl
    have whichGCS : (acc.acctype == AccessType.AccessType_GCS) = false := by rw [data]; rfl
    have gcsRun : HaveGCS () s2 = .ok (featureAt s2.regs .FEAT_GCS) s2 := by
        rw [HaveGCS, feature_run]
    simp only [which, whichDC, whichIC, whichGCS, overlay, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ite_false, nr, nw, noTags]
    refine Runs.bind (Runs.bind ⟨_, s2, gcsRun, Runs.pure ?_⟩)
    refine Runs.pure ⟨frame, ?_⟩
    have afetch : a.fetch = false := which
    by_cases r : (acc.read && !expected.r) = true <;>
      by_cases wrt : (acc.write && !expected.w) = true <;>
      simp [permissionResult, a, accessOf, which, expected, r, wrt, hyp.zero.2.2.1]

-- CORE: InScope keeps the tag-store and AArch32-specific alignment arms dead.
theorem alignment_ok {s s0 : State} {va : BitVec 64} {c : Cfg} {w : S1TTWParams}
    {acc : AccessDescriptor} (scope : InScope s va acc c) (aligned : Bool)
    (d : BitVec 64) (m : MemoryAttributes)
    (attrs : let a := c.attrs (accessOf acc aligned) d.toNat
             maRel a.mairByte (BitVec.ofNat 2 a.sh) m) :
    let a := accessOf acc aligned
    RegsVal (AArch64_S1HasAlignmentFault acc aligned w.ntlsmd m) s0
      (!a.fetch && (c.attrs a d.toNat).device && !a.aligned) := by
  dsimp only
  intro t _
  have dev := maRel_device attrs
  rcases scope.kind with kind | kind | kind
  · have fetch : (acc.acctype == AccessType.AccessType_IFETCH) = false := by rw [kind]; rfl
    have zero : (acc.acctype == AccessType.AccessType_DCZero) = false := by rw [kind]; rfl
    obtain ⟨_, _, _, _, noTag, noLdSm⟩ := scope.plain
    simp [AArch64_S1HasAlignmentFault, fetch, zero, noTag, noLdSm,
      HaveMTEExt, feature_run, bind, EStateM.bind, pure, EStateM.pure, accessOf, dev, Attrs.device]
  · have fetch : (acc.acctype == AccessType.AccessType_IFETCH) = true := by rw [kind]; rfl
    simp [AArch64_S1HasAlignmentFault, fetch, accessOf]
    rfl
  · have fetch : (acc.acctype == AccessType.AccessType_IFETCH) = false := by rw [kind]; rfl
    have zero : (acc.acctype == AccessType.AccessType_DCZero) = false := by rw [kind]; rfl
    obtain ⟨_, _, _, _, noTag, noLdSm⟩ := scope.plain
    simp [AArch64_S1HasAlignmentFault, fetch, zero, noTag, noLdSm,
      HaveMTEExt, feature_run, bind, EStateM.bind, pure, EStateM.pure, accessOf, dev, Attrs.device]

end IsaWitness.Std.Translate.Proof
