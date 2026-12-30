/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.S3DcTranslate
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.OpenIgp
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcAlignment
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcPerms
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcAlt
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcS1
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcTopAddr
import IsaWitness.ModelIface.Arch.Translate.Internal.PropsAddr
import IsaWitness.ModelIface.Arch.Memory.Internal.MpamIFetch

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Regime

namespace IsaWitness.ModelIface.Arch.Translate.DcTranslateProof
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hIgp : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
  [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

private theorem bind_okD {α β : Type} {x : SailM α} {k : α → SailM β}
    {s s' : State} {a : α} (h : x s = .ok a s') : (x >>= k) s = k a s' := by
  change EStateM.bind x k s = k a s'; rw [EStateM.bind, h]

private theorem skipState_append_dc (xs ys : List Nat) (s : State) :
    skipState (xs ++ ys) s = skipState ys (skipState xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih (bumpState x s)

private theorem skipState_mem_dc (ks : List Nat) (s : State) : (skipState ks s).mem = s.mem := by
  induction ks generalizing s with
  | nil => rfl
  | cons _ ks ih => exact ih _

private theorem skipState_tags_dc (ks : List Nat) (s : State) : (skipState ks s).tags = s.tags := by
  induction ks generalizing s with
  | nil => rfl
  | cons _ ks ih => exact ih _

private theorem security0_nonSecure {r : Regs}
    (hNoRme : featureAt r .FEAT_RME = false) (hEl3 : haveEL r EL3 = true)
    (hNs : _get_SCR_EL3_Type_NS (Register.SCR_EL3.get r) = 1#1) :
    Mem.security0 r = .SS_NonSecure := by
  unfold Mem.security0
  simp only [hNoRme, hEl3, hNs, Bool.false_eq_true, Bool.not_true, ↓reduceIte, beq_self_eq_true]

private theorem genMpamCur_cache_run (atyp : AccessType)
    (heq : GenMPAMcurEL atyp = GenMPAMcurEL .AccessType_GPR)
    (r : Regs) (s : State) (hs : s.regs = r)
    (h0 : r.PSTATE.EL = EL0) (h32 : noAArch32Above r) (h64 : featureAt r .FEAT_AA64EL0 = true)
    (hv : SecurityEncodingValid r) (hn : r.PSTATE.nRW = 0#1) :
    GenMPAMcurEL atyp s = .ok (Mem.mpamGPR0 r) (skipState (Mem.mpamGPR0Sites r) s) := by
  rw [heq]; exact Mem.genMpamCur_run r s hs h0 h32 h64 hv hn

private theorem newAccDesc_cache_run (atyp : AccessType)
    (heq : GenMPAMcurEL atyp = GenMPAMcurEL .AccessType_GPR)
    (s : State) (h0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hv : SecurityEncodingValid s.regs) (hn : s.regs.PSTATE.nRW = 0#1)
    (hNoRme : featureAt s.regs .FEAT_RME = false) (hEl3 : haveEL s.regs EL3 = true)
    (hNs : _get_SCR_EL3_Type_NS (Register.SCR_EL3.get s.regs) = 1#1) :
    ∃ acc, NewAccDesc atyp s = .ok acc (skipState (Mem.accSites s.regs) (bumpState 769 s)) ∧
      acc.acctype = atyp ∧ acc.el = EL0 ∧ acc.ss = .SS_NonSecure ∧
      acc.read = false ∧ acc.write = false ∧
      acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false := by
  let s1 := bumpState 769 s
  let t1 := skipState (Mem.security0Sites s.regs) s1
  have ht1 : t1.regs = s.regs := by simp [t1, s1, skipState_regs, bumpState]
  have hss : Mem.security0 s.regs = .SS_NonSecure := security0_nonSecure hNoRme hEl3 hNs
  have hEq : NewAccDesc atyp s =
      .ok { Mem.adDraw s with
        acctype := atyp, el := s.regs.PSTATE.EL, ss := Mem.security0 s.regs,
        acqsc := false, acqpc := false, relsc := false, limitedordered := false,
        exclusive := false, atomicop := false, nontemporal := false,
        read := false, write := false, pan := false, transactional := false,
        nonfault := false, firstfault := false, first := false, contiguous := false,
        streamingsve := false, ls64 := false, mops := false, rcw := false, rcws := false,
        a32lsmd := false, tagchecked := false, tagaccess := false, mpam := Mem.mpamGPR0 s.regs,
        noret := false }
        (skipState (Mem.accSites s.regs) (bumpState 769 s)) := by
    unfold NewAccDesc
    simp only [bind_assoc]
    refine (bind_okD (occLabel_run 769 s)).trans ?_
    refine (bind_okD (Mem.adDraw_eq s)).trans ?_
    refine (bind_okD (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := s1) rfl).trans ?_
    refine (bind_okD (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := s1) rfl).trans ?_
    refine (bind_okD (Mem.securityStateAtEL_run' _ h0 s1 h32 hv)).trans ?_
    refine (bind_okD (genMpamCur_cache_run atyp heq s.regs t1 ht1 h0 h32 h64 hv hn)).trans ?_
    simp only [Mem.accSites, skipState_append_dc, pure, EStateM.pure]
    rfl
  exact ⟨_, hEq, rfl, h0, hss, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def updCache (a : AccessDescriptor) (cr : CacheRecord) : AccessDescriptor :=
  let a1 : AccessDescriptor := { a with cacheop := cr.cacheop }
  let a2 : AccessDescriptor := { a1 with cachetype := cr.cachetype }
  { a2 with opscope := cr.opscope }

private theorem updCache_fields (a : AccessDescriptor) (cr : CacheRecord) :
    (updCache a cr).el = a.el ∧ (updCache a cr).ss = a.ss ∧
    (updCache a cr).read = a.read ∧ (updCache a cr).write = a.write ∧
    (updCache a cr).acctype = a.acctype ∧ (updCache a cr).transactional = a.transactional ∧
    (updCache a cr).nonfault = a.nonfault ∧ (updCache a cr).firstfault = a.firstfault ∧
    (updCache a cr).ls64 = a.ls64 ∧ (updCache a cr).tagaccess = a.tagaccess ∧
    (updCache a cr).a32lsmd = a.a32lsmd :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem translateAddress_cache_pf {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (I : DcScope s va acc c) (size : Int) :
    ∃ ad u, AArch64_TranslateAddress va acc true size s = .ok ad u ∧
      ∃ o up, Agrees s va acc c o ad ∧
        u.regs = s.regs ∧ u.mem = applyUpdate c.ee s.mem up ∧ u.tags = s.tags ∧
        DcEvidence c (memOf s) acc va o up ∧
        (∀ k l, o = .fault k l →
          ad.fault.secondstage = false ∧ ad.fault.gpcf.gpf = .GPCF_None) := by
  have hstep : StDcS1 := s1translate_cache_of dc_checkPerms_ok dc_alignment_ok dc_leaf_alt
  obtain ⟨ad, u, hrun, o, up, evs, hag, hupd, hev, hfg⟩ := translateAddress_cache hstep I size
  exact ⟨ad, u, hrun, o, up, hag, hupd.1, hupd.2.1, hupd.2.2.2.2.2.2, hev, hfg⟩

theorem s1Enabled_cache_eq_pf {s : State} {r : Regime} {a : AccessDescriptor}
    (hv1 : isV1Regime r = true) (hk : DcKind a) :
    runVal (AArch64_S1Enabled r a.acctype) s =
      runVal (AArch64_S1Enabled r .AccessType_GPR) s := by
  cases r <;> simp only [isV1Regime] at hv1
  all_goals try cases hv1
  all_goals rcases hk.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> rfl

theorem dcConstruct_run_pf {u : State} (cr : CacheRecord)
    (h0 : u.regs.PSTATE.EL = EL0) (h32 : noAArch32Above u.regs)
    (h64 : featureAt u.regs .FEAT_AA64EL0 = true) (hv : SecurityEncodingValid u.regs)
    (hn : u.regs.PSTATE.nRW = 0#1)
    (hNoRme : featureAt u.regs .FEAT_RME = false) (hEl3 : haveEL u.regs EL3 = true)
    (hNs : _get_SCR_EL3_Type_NS (Register.SCR_EL3.get u.regs) = 1#1) :
    (∃ acc t, CreateAccDescDC cr u = .ok acc t ∧
      t.regs = u.regs ∧ t.mem = u.mem ∧ t.tags = u.tags ∧
      acc.el = EL0 ∧ acc.ss = SecurityState.SS_NonSecure ∧ DcKind acc ∧
      acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false) ∧
    (∃ acc t, CreateAccDescIC cr u = .ok acc t ∧
      t.regs = u.regs ∧ t.mem = u.mem ∧ t.tags = u.tags ∧
      acc.el = EL0 ∧ acc.ss = SecurityState.SS_NonSecure ∧ DcKind acc ∧
      acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false) := by
  let t := skipState (Mem.accSites u.regs) (bumpState 769 u)
  have htr : t.regs = u.regs := by simp only [t, skipState_regs]; rfl
  have htm : t.mem = u.mem := skipState_mem_dc _ _
  have htt : t.tags = u.tags := skipState_tags_dc _ _
  constructor
  · have heq : GenMPAMcurEL .AccessType_DC = GenMPAMcurEL .AccessType_GPR := by
      funext s; unfold GenMPAMcurEL GenMPAMatEL; rfl
    obtain ⟨acc, hrun, hat, hel, hss, hrd, hwr, htx, hnf, hff, hls, hta, ha32⟩ :=
      newAccDesc_cache_run .AccessType_DC heq u h0 h32 h64 hv hn hNoRme hEl3 hNs
    have hr' : CreateAccDescDC cr u = .ok (updCache acc cr) t := by
      unfold CreateAccDescDC; rw [bind_okD hrun]; rfl
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := updCache_fields acc cr
    exact ⟨updCache acc cr, t, hr', htr, htm, htt, e1.trans hel, e2.trans hss,
      ⟨e3.trans hrd, Or.inl ⟨e5.trans hat, e4.trans hwr⟩⟩,
      e6.trans htx, e7.trans hnf, e8.trans hff, e9.trans hls, e10.trans hta, e11.trans ha32⟩
  · let s1 := bumpState 769 u
    let t1 := skipState (Mem.security0Sites u.regs) s1
    have ht1 : t1.regs = u.regs := by simp [t1, s1, skipState_regs, bumpState]
    have hss : Mem.security0 u.regs = .SS_NonSecure := security0_nonSecure hNoRme hEl3 hNs
    have hmpam : GenMPAMcurEL .AccessType_IC t1 =
        .ok (Mem.mpamIFetch0 u.regs) (skipState (Mem.mpamIFetch0Sites u.regs) t1) := by
      have heq : GenMPAMcurEL .AccessType_IC = GenMPAMcurEL .AccessType_IFETCH := by
        funext q; unfold GenMPAMcurEL GenMPAMatEL; rfl
      rw [heq]; unfold GenMPAMcurEL
      refine (bind_okD (x := readReg Register.PSTATE) (a := t1.regs.PSTATE) (s' := t1) rfl).trans ?_
      change GenMPAMatEL .AccessType_IFETCH t1.regs.PSTATE.EL t1 = _
      rw [ht1, h0]
      exact Mem.genMpamIFetch_run u.regs h32 h64 t1 ht1 hv hn
    let tIC := skipState (Mem.mpamIFetch0Sites u.regs) t1
    have hrun : ∃ acc, NewAccDesc .AccessType_IC u = .ok acc tIC ∧
        acc.acctype = .AccessType_IC ∧ acc.el = EL0 ∧ acc.ss = .SS_NonSecure ∧
        acc.read = false ∧ acc.write = false ∧
        acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
        acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false := by
      have hEq : NewAccDesc .AccessType_IC u =
          .ok { Mem.adDraw u with
            acctype := .AccessType_IC, el := u.regs.PSTATE.EL, ss := Mem.security0 u.regs,
            acqsc := false, acqpc := false, relsc := false, limitedordered := false,
            exclusive := false, atomicop := false, nontemporal := false,
            read := false, write := false, pan := false, transactional := false,
            nonfault := false, firstfault := false, first := false, contiguous := false,
            streamingsve := false, ls64 := false, mops := false, rcw := false, rcws := false,
            a32lsmd := false, tagchecked := false, tagaccess := false,
            mpam := Mem.mpamIFetch0 u.regs, noret := false } tIC := by
        unfold NewAccDesc
        simp only [bind_assoc]
        refine (bind_okD (occLabel_run 769 u)).trans ?_
        refine (bind_okD (Mem.adDraw_eq u)).trans ?_
        refine (bind_okD (x := readReg Register.PSTATE)
          (a := u.regs.PSTATE) (s' := s1) rfl).trans ?_
        refine (bind_okD (x := readReg Register.PSTATE)
          (a := u.regs.PSTATE) (s' := s1) rfl).trans ?_
        refine (bind_okD (Mem.securityStateAtEL_run' _ h0 s1 h32 hv)).trans ?_
        refine (bind_okD hmpam).trans ?_
        simp only [pure, EStateM.pure]
        rfl
      exact ⟨_, hEq, rfl, h0, hss, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨acc, hrun, hat, hel, hss', hrd, hwr, htx, hnf, hff, hls, hta, ha32⟩ := hrun
    have hr' : CreateAccDescIC cr u = .ok (updCache acc cr) tIC := by
      unfold CreateAccDescIC; rw [bind_okD hrun]; rfl
    have htrIC : tIC.regs = u.regs := by simp only [tIC, skipState_regs, ht1]
    have htmIC : tIC.mem = u.mem := (skipState_mem_dc _ _).trans (skipState_mem_dc _ _)
    have httIC : tIC.tags = u.tags := (skipState_tags_dc _ _).trans (skipState_tags_dc _ _)
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := updCache_fields acc cr
    exact ⟨updCache acc cr, tIC, hr', htrIC, htmIC, httIC, e1.trans hel, e2.trans hss',
      ⟨e3.trans hrd, Or.inr (Or.inl ⟨e5.trans hat, e4.trans hwr⟩)⟩,
      e6.trans htx, e7.trans hnf, e8.trans hff, e9.trans hls, e10.trans hta, e11.trans ha32⟩

theorem dcZero_fields_pf {r : Regs} {acc : AccessDescriptor} {s0 t0 : State}
    (hs0 : s0.regs = r) (hrun : CreateAccDescDCZero false true s0 = .ok acc t0)
    (h0 : r.PSTATE.EL = EL0) (h32 : noAArch32Above r)
    (h64 : featureAt r .FEAT_AA64EL0 = true) (hv : SecurityEncodingValid r)
    (hn : r.PSTATE.nRW = 0#1) (htme : featureAt r .FEAT_TME = false)
    (hNoRme : featureAt r .FEAT_RME = false) (hEl3 : haveEL r EL3 = true)
    (hNs : _get_SCR_EL3_Type_NS (Register.SCR_EL3.get r) = 1#1) :
    acc.el = EL0 ∧ acc.ss = SecurityState.SS_NonSecure ∧ DcKind acc ∧
    acc.acctype = .AccessType_DCZero ∧
    acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
    acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false := by
  subst hs0
  have heq : GenMPAMcurEL .AccessType_DCZero = GenMPAMcurEL .AccessType_GPR := by
    funext s; unfold GenMPAMcurEL GenMPAMatEL; rfl
  obtain ⟨ad, hnew, hat, hel, hss, hrd, _, _, hnf, hff, hls, _, ha32⟩ :=
    newAccDesc_cache_run .AccessType_DCZero heq s0 h0 h32 h64 hv hn hNoRme hEl3 hNs
  let t := skipState (Mem.accSites s0.regs) (bumpState 769 s0)
  have htr : t.regs = s0.regs := by simp only [t, skipState_regs]; rfl
  have hT : HaveTME () t = .ok false t := by rw [HaveTME, feature_run, htr, htme]
  unfold CreateAccDescDCZero at hrun
  rw [bind_okD hnew] at hrun
  simp only [bind, EStateM.bind,
    show HaveTME () (skipState (Mem.accSites s0.regs) (bumpState 769 s0)) =
      .ok false (skipState (Mem.accSites s0.regs) (bumpState 769 s0)) from hT,
    Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure] at hrun
  have hacc := (EStateM.Result.ok.inj hrun).1
  subst hacc
  exact ⟨hel, hss, ⟨hrd, Or.inr (Or.inr ⟨hat, rfl⟩)⟩, hat, rfl, hnf, hff, hls, rfl, ha32⟩

private theorem alignBits_toNat_dc (x : BitVec 64) (n : Nat) (hn : 0 < n) :
    (Align_bits x (n : Int)).toNat = x.toNat / n * n := by
  unfold Align_bits Align_int Slice_int get_slice_int fdiv_int
  simp [Sail.BitVec.toNatInt]
  have hlt := x.isLt
  have hle : x.toNat / n * n ≤ x.toNat := Nat.div_mul_le_self _ _
  split
  · next h =>
    have : (x.toNat : Int) < 0 := decide_eq_true_eq.mp h.1
    omega
  · split
    · omega
    · rw [(show ((x.toNat : Int) / (n : Int)) * (n : Int) = ((x.toNat / n * n : Nat) : Int) by
            push_cast; rfl),
        Int.emod_eq_of_lt (by omega)
          (by show ((x.toNat / n * n : Nat) : Int) < 2 ^ (64 + 1); omega),
        Int.toNat_natCast, Nat.mod_eq_of_lt (by omega)]

private theorem slice_ne_dc (x : BitVec 56) (K : BitVec 40) (h : x.toNat >>> 16 ≠ K.toNat) :
    (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb x 55 16) == K) = false := by
  rw [beq_eq_false_iff_ne]
  intro he
  apply h
  rw [← he]
  have hlt : x.toNat >>> 16 < 2 ^ 40 := by
    rw [Nat.shiftRight_eq_div_pow]; have := x.isLt; omega
  simp only [Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb]
  rw [BitVec.extractLsb_toNat]
  exact (Nat.mod_eq_of_lt hlt).symm

theorem dcTranslate_open_pf :
    IsaWitness.ModelIface.Arch.S3DcTranslate.Facts where
  translateAddress_cache := fun I size => translateAddress_cache_pf I size
  s1Enabled_cache_eq := fun hv1 hk => s1Enabled_cache_eq_pf hv1 hk
  dcConstruct_run := fun cr h0 h32 h64 hv hn hNoRme hEl3 hNs =>
    dcConstruct_run_pf cr h0 h32 h64 hv hn hNoRme hEl3 hNs
  dcZero_fields := fun hs0 hrun h0 h32 h64 hv hn htme hNoRme hEl3 hNs =>
    dcZero_fields_pf hs0 hrun h0 h32 h64 hv hn htme hNoRme hEl3 hNs
  offsetKept := fun c m a va alt pa attrs ng gp hm ho =>
    IsaWitness.Std.Translate.offsetKept c m a va alt pa attrs ng gp hm ho
  alignBits_toNat_n := alignBits_toNat_dc
  slice_ne := slice_ne_dc

end IsaWitness.ModelIface.Arch.Translate.DcTranslateProof
