/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.S3DcTranslate
public import IsaWitness.Cycle.Proof.S3V2.Defs

/-!
# S3 V2 `dcLeavesResV2_proved` (`DcLeavesResV2 canon`, D879 CP2)

Verbatim Cycle-side port of v10 `S3DcClosed` + `DcVa.{DcScopeIntro, DcOutcome, DcZeroScope,
DcZvaFrame, DcContracts}` over `ArchFacts.Translate.DcTranslate.Open` (the ModelIface/Arch
ArmFull-unfolding obligations) and a small Cycle kit class (`DcKit`) for the `TakenInv` /
`InScope` transport lemmas. Zero `ArmFull` unfolding (C9).
-/

set_option autoImplicit false
namespace IsaWitness.Cycle.Proof.S3V2.DcClosed
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.Proof.DcVa IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.DcTranslate

/-- Small Cycle-side transport lemmas (from v10 `S3MemStateFacts` / `TakenInv` / `RunOK2`) used
by `DcClosed`. -/
public class DcKit (canon : InventoryWitnesses) : Prop where
  execInvW_same : ∀ {W : Footprint} {sX s t : State},
    t.regs = s.regs → t.mem = s.mem → t.tags = s.tags → ExecInvW W sX s → ExecInvW W sX t
  execInvW_walkUpdate : ∀ {W : Footprint} {sX s t : State} {va : BitVec 64} {c : Cfg}
    {a : Access} {alt : Alt} {lu : LeafUpdate},
    ExecInvW W sX s → cfgAt s va = some c →
    alt ∈ (translate c (memOf s) a va).alts → alt.update = some lu →
    t.regs = s.regs → t.mem = applyUpdate c.ee s.mem (some lu) → t.tags = s.tags →
    ExecInvW W sX t
  inScope_of_execInvW : ∀ {W : Footprint} {sX u : State},
    DataMemoryBacked sX → ExecInvW W sX u → ∀ (va : BitVec 64) (g : AccessDescriptor),
    g.el = EL0 → g.ss = SecurityState.SS_NonSecure → g.acctype = .AccessType_GPR →
    (g.transactional = false ∧ g.nonfault = false ∧ g.firstfault = false ∧
      g.ls64 = false ∧ g.tagaccess = false ∧ g.a32lsmd = false) →
    ∃ c, InScope u va g c ∧ isV1Regime c.regime = true
  takenInv_translate : ∀ {sX u : State} {va : BitVec 64} {c : Cfg} (a : Access),
    TakenInv sX u → cfgAt sX va = some c →
    ∀ alt ∈ (translate c (memOf u) a va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        ∃ alt0 ∈ (translate c (memOf sX) a va).alts, alt0.outcome = .ok pa attrs ng gp
  zeroBlock_of_gapCtx : ∀ {W : Footprint} {sX u : State},
    GapCtx canon W sX → ExecInvW W sX u → ZeroBlockWellFormed u.regs


public section

private theorem zvaSize_eq (r : Regs) :
    zvaSize r = 4 * 2 ^ (_get_DCZID_EL0_Type_BS (Register.DCZID_EL0.get r)).toNat := by
  have e : ((4 : Int) * (2 : Int) ^
      (((_get_DCZID_EL0_Type_BS (Register.DCZID_EL0.get r)).toNat : Nat) : Int)) =
      ((4 * 2 ^ (_get_DCZID_EL0_Type_BS (Register.DCZID_EL0.get r)).toNat : Nat) : Int) := by
    show (4 : Int) * (2 : Int) ^ (_get_DCZID_EL0_Type_BS (Register.DCZID_EL0.get r)).toNat = _
    simp [Int.natCast_mul, Int.natCast_pow]
  unfold zvaSize
  dsimp only
  exact (congrArg Sail.Int.toNatChecked e).trans
    ((Sail.Int.toNatChecked_of_nonneg _ (Int.natCast_nonneg _)).trans (Int.toNat_natCast _))

private theorem exec_el0_facts {W : Footprint} {sX u : State} (hu : ExecInvW W sX u) :
    u.regs.PSTATE.EL = EL0 ∧ noAArch32Above u.regs ∧
    featureAt u.regs .FEAT_AA64EL0 = true ∧ SecurityEncodingValid u.regs ∧
    u.regs.PSTATE.nRW = 0#1 ∧ featureAt u.regs .FEAT_TME = false :=
  ⟨hu.1.1.1.1.user.el0, hu.1.1.1.1.user.noAArch32Above, hu.1.1.1.1.user.aa64el0,
   hu.1.1.1.1.user.securityEncoding, hu.1.1.1.1.user.aarch64, hu.1.1.2.1.1.2.1⟩

private theorem dataMemoryBacked_of_gapCtx {canon : InventoryWitnesses}
    (hReachInv : S3V2F.reachExec_execInv canon)
    {W : Footprint} {sX : State} (hC : GapCtx canon W sX) : DataMemoryBacked sX := by
  obtain ⟨_, _, _, _, _, _, _, H, hReach⟩ := hC.reach
  exact (hReachInv H hReach).2.1

/-- `DcScope` from `GapCtx`, `ExecInvW`, and plain cache descriptor fields. -/
theorem dcScope_of_fields_backed {canon : InventoryWitnesses}
    [hDc : IsaWitness.ModelIface.Arch.S3DcTranslate.Facts]
    [hK : DcKit canon]
    {W : Footprint} {sX u : State}
    (ram : DataMemoryBacked sX) (hu : ExecInvW W sX u) (va : BitVec 64) (a : AccessDescriptor)
    (hel : a.el = EL0) (hns : a.ss = SecurityState.SS_NonSecure) (hk : DcKind a)
    (hp : a.transactional = false ∧ a.nonfault = false ∧ a.firstfault = false ∧
      a.ls64 = false ∧ a.tagaccess = false ∧ a.a32lsmd = false) :
    ∃ c, DcScope u va a c := by
  let g : AccessDescriptor := { a with acctype := AccessType.AccessType_GPR }
  obtain ⟨c, I, hv1⟩ := hK.inScope_of_execInvW ram hu va g
    hel hns rfl hp
  have same : Translate.accessOf a true = Translate.accessOf g true := by
    unfold Translate.accessOf
    rcases hk.2 with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> rfl
  refine ⟨c, I.cfg, hel, hns, hk, hp, ?_, I.execEL0, I.aarch64, I.aa64el0, I.noA32,
    I.curSS, I.noSPE, I.debugQuiet, ?_⟩
  · exact (hDc.s1Enabled_cache_eq hv1 hk).trans I.s1on
  · rw [same]
    exact I.descMem

theorem dcScope_of_fields {canon : InventoryWitnesses}
    [hDc : IsaWitness.ModelIface.Arch.S3DcTranslate.Facts]
    (hReachInv : S3V2F.reachExec_execInv canon) [hK : DcKit canon]
    {W : Footprint} {sX u : State}
    (hC : GapCtx canon W sX) (hu : ExecInvW W sX u) (va : BitVec 64) (a : AccessDescriptor)
    (hel : a.el = EL0) (hns : a.ss = SecurityState.SS_NonSecure) (hk : DcKind a)
    (hp : a.transactional = false ∧ a.nonfault = false ∧ a.firstfault = false ∧
      a.ls64 = false ∧ a.tagaccess = false ∧ a.a32lsmd = false) :
    ∃ c, DcScope u va a c :=
  dcScope_of_fields_backed (canon := canon)
    (dataMemoryBacked_of_gapCtx hReachInv hC) hu va a hel hns hk hp

private theorem cacheFrame {canon : InventoryWitnesses} [hK : DcKit canon]
    {W : Footprint} {sX s t : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg}
    (hs : ExecInvW W sX s) (I : DcScope s va acc c)
    {o : Translate.Outcome} {up : Option LeafUpdate}
    (hr : t.regs = s.regs) (hm : t.mem = applyUpdate c.ee s.mem up) (ht : t.tags = s.tags)
    (ev : DcEvidence c (memOf s) acc va o up) :
    ExecInvW W sX t := by
  cases up with
  | none => exact hK.execInvW_same hr hm ht hs
  | some lu =>
    obtain ⟨a, alt, member, eq⟩ := ev.1 lu rfl
    exact hK.execInvW_walkUpdate hs I.cfg member eq hr hm ht

/-- Every outcome of an aligned cache translation satisfies `DcTranslateOutcome`. -/
theorem dcTranslateOutcome_cache {canon : InventoryWitnesses}
    [hDc : IsaWitness.ModelIface.Arch.S3DcTranslate.Facts] [hK : DcKit canon]
    {W : Footprint} {sX s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg}
    (hs : ExecInvW W sX s) (I : DcScope s va acc c) (size : Int) :
    DcTranslateOutcome W sX s (AArch64_TranslateAddress va acc true size s) := by
  obtain ⟨ad, u, hrun, o, up, agree, hr, hm, ht, ev, fields⟩ := hDc.translateAddress_cache I size
  have hu := cacheFrame (canon := canon) hs I hr hm ht ev
  rw [hrun]
  refine ⟨?_, fun _ _ h => by cases h⟩
  intro ad' u' he
  cases he
  refine ⟨fun _ => hu, fun hf => ?_⟩
  cases o with
  | ok pa attrs ng gp =>
    simp only [Agrees] at agree
    have hnone : ad.fault.statuscode = Fault.Fault_None := agree.2.1
    have hf' : (ad.fault.statuscode != Fault.Fault_None) = true := hf
    rw [hnone] at hf'
    exact absurd hf' (by decide)
  | fault k l =>
    simp only [Agrees] at agree
    obtain ⟨stage, gpc⟩ := fields k l rfl
    have level := ev.2.2 k l rfl
    obtain ⟨_, code, lvl, access⟩ := agree
    refine ⟨⟨?_, ?_, ?_, stage, gpc, ?_⟩, ?_, hr, ht, hu.1.1.2.2.2.2.2⟩
    · rw [code]
      cases k <;> simp [FaultKind.code]
    · rw [lvl]; omega
    · rw [lvl]; omega
    · rw [access]; exact I.plain.2.2.2.1
    · rw [access]
      rcases I.kind.2 with h | h | h <;> rw [h.1] <;> rfl

/-- Bind a clean cache descriptor constructor with `dcTranslateOutcome_cache`. -/
theorem dcTranslateOutcome_bind {canon : InventoryWitnesses}
    [hDc : IsaWitness.ModelIface.Arch.S3DcTranslate.Facts] [hK : DcKit canon]
    {W : Footprint} {sX u t : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} {x : SailM AccessDescriptor}
    (hu : ExecInvW W sX u) (size : Int)
    (hrun : x u = .ok acc t)
    (hr : t.regs = u.regs) (hm : t.mem = u.mem) (ht : t.tags = u.tags)
    (hI : DcScope t va acc c) :
    DcTranslateOutcome W sX u ((x >>= fun a => AArch64_TranslateAddress va a true size) u) := by
  have htInv := hK.execInvW_same hr hm ht hu
  have htr := dcTranslateOutcome_cache (canon := canon) htInv hI size
  change DcTranslateOutcome W sX u (EStateM.bind x (fun a =>
    AArch64_TranslateAddress va a true size) u)
  simp only [EStateM.bind, hrun]
  refine ⟨fun ad' u' he => ?_, htr.2⟩
  obtain ⟨h1, h2⟩ := htr.1 ad' u' he
  refine ⟨h1, fun hf => ?_⟩
  obtain ⟨hsh, hac, hr', ht', hti⟩ := h2 hf
  exact ⟨hsh, hac, hr'.trans hr, ht'.trans ht, hti⟩

/-- The DC / IC translation contract from `GapCtx`. -/
theorem dcTranslate_contract {canon : InventoryWitnesses}
    [hDc : IsaWitness.ModelIface.Arch.S3DcTranslate.Facts]
    (hReachInv : S3V2F.reachExec_execInv canon) [hK : DcKit canon]
    {W : Footprint} {sX : State} (hC : GapCtx canon W sX) :
    DcTranslateContract W sX := by
  constructor
  · intro cr va size u hu
    obtain ⟨h0, h32, h64, hv, hn, _⟩ := exec_el0_facts hu
    obtain ⟨⟨acc, t, hrun, hr, hm, ht, hel, hns, hk, hp⟩, _⟩ :=
      hDc.dcConstruct_run cr h0 h32 h64 hv hn hu.1.1.1.2.1 hu.1.1.1.2.2.1 hu.1.1.1.2.2.2
    have htInv := hK.execInvW_same hr hm ht hu
    obtain ⟨c, hI⟩ := dcScope_of_fields hReachInv hC htInv va acc hel hns hk hp
    exact dcTranslateOutcome_bind (canon := canon) hu size hrun hr hm ht hI
  · intro cr va size u hu
    obtain ⟨h0, h32, h64, hv, hn, _⟩ := exec_el0_facts hu
    obtain ⟨_, ⟨acc, t, hrun, hr, hm, ht, hel, hns, hk, hp⟩⟩ :=
      hDc.dcConstruct_run cr h0 h32 h64 hv hn hu.1.1.1.2.1 hu.1.1.1.2.2.1 hu.1.1.1.2.2.2
    have htInv := hK.execInvW_same hr hm ht hu
    obtain ⟨c, hI⟩ := dcScope_of_fields hReachInv hC htInv va acc hel hns hk hp
    exact dcTranslateOutcome_bind (canon := canon) hu size hrun hr hm ht hI

/-- `DcScope` for any `DcZeroDesc` descriptor. -/
theorem dcZero_scope_backed {canon : InventoryWitnesses}
    [hDc : IsaWitness.ModelIface.Arch.S3DcTranslate.Facts]
    [hK : DcKit canon]
    {W : Footprint} {sX u : State}
    (ram : DataMemoryBacked sX) (hu : ExecInvW W sX u) (va : BitVec 64)
    (acc : AccessDescriptor) (hd : DcZeroDesc u.regs acc) :
    ∃ c, DcScope u va acc c ∧ acc.acctype = .AccessType_DCZero := by
  obtain ⟨s0, t0, hs0, hrun⟩ := hd
  obtain ⟨h0, h32, h64, hv, hn, htme⟩ := exec_el0_facts hu
  obtain ⟨hel, hns, hk, hz, hp⟩ := hDc.dcZero_fields hs0 hrun h0 h32 h64 hv hn htme
    hu.1.1.1.2.1 hu.1.1.1.2.2.1 hu.1.1.1.2.2.2
  obtain ⟨c, hI⟩ := dcScope_of_fields_backed (canon := canon) ram hu va acc hel hns hk hp
  exact ⟨c, hI, hz⟩

theorem dcZero_scope {canon : InventoryWitnesses}
    [hDc : IsaWitness.ModelIface.Arch.S3DcTranslate.Facts]
    (hReachInv : S3V2F.reachExec_execInv canon) [hK : DcKit canon]
    {W : Footprint} {sX u : State}
    (hC : GapCtx canon W sX) (hu : ExecInvW W sX u) (va : BitVec 64)
    (acc : AccessDescriptor) (hd : DcZeroDesc u.regs acc) :
    ∃ c, DcScope u va acc c ∧ acc.acctype = .AccessType_DCZero :=
  dcZero_scope_backed (canon := canon)
    (dataMemoryBacked_of_gapCtx hReachInv hC) hu va acc hd

/-- The DCZero translation contract from `GapCtx`. -/
theorem dcZeroTranslate_contract {canon : InventoryWitnesses}
    [hDc : IsaWitness.ModelIface.Arch.S3DcTranslate.Facts]
    (hReachInv : S3V2F.reachExec_execInv canon) [hK : DcKit canon]
    {W : Footprint} {sX : State} (hC : GapCtx canon W sX) :
    DcZeroTranslateContract W sX := by
  intro acc va size u hu hd
  obtain ⟨_, hI, _⟩ := dcZero_scope hReachInv hC hu va acc hd
  exact dcTranslateOutcome_cache (canon := canon) hu hI size

private theorem block_dvd
    {r : Regs} (h : ZeroBlockWellFormed r) :
    0 < zvaSize r ∧ zvaSize r ∣ 4096 := by
  let b := (_get_DCZID_EL0_Type_BS (Register.DCZID_EL0.get r)).toNat
  have e : zvaSize r = 2 ^ (2 + b) := by
    rw [zvaSize_eq, Nat.pow_add]
  have le : zvaSize r ≤ 2048 := by
    rw [zvaSize_eq]; exact h.1
  rw [e] at le ⊢
  exact ⟨Nat.pow_pos (by decide), Nat.pow_dvd_pow 2
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (show 2 ^ (2 + b) ≤ 2 ^ 12 by omega))⟩

private theorem block_fit {n pa : Nat} (hn : n ∣ 4096) (ha : n ∣ pa) (i : Nat) (hi : i < n) :
    pa % 4096 + i < 4096 := by
  have hd := Nat.dvd_sub hn ((Nat.dvd_mod_iff hn).mpr ha)
  have := Nat.le_of_dvd (by omega) hd
  omega

private theorem granuleBits_ge (t : TGx) : 12 ≤ granuleBits t := by
  cases t <;> decide

private theorem zva_byte
    [hDc : IsaWitness.ModelIface.Arch.S3DcTranslate.Facts]
    {sX : State} (hb : DataMemoryBacked sX) {r : Regs}
    (hz : ZeroBlockWellFormed r) {x : BitVec 64} {c : Cfg} {a : Access}
    (cfg : cfgAt sX (Align_bits x (zvaSize r)) = some c) (hf : a.fetch = false)
    (hw : a.write = true) {alt : Alt}
    (mem : alt ∈ (translate c (memOf sX) a (Align_bits x (zvaSize r))).alts)
    {pa : BitVec 56} {attrs : Attrs} {ng gp : Bool}
    (ok : alt.outcome = .ok pa.toNat attrs ng gp) (i : Nat) (hi : i < zvaSize r) :
    ZvaByteOK sX (pa + BitVec.ofNat 56 i) := by
  obtain ⟨pos, dvd⟩ := block_dvd hz
  have kept := hDc.offsetKept c _ _ _ _ _ _ _ _ mem ok
  have gran : 4096 ∣ 2 ^ granuleBits c.tgx :=
    Nat.pow_dvd_pow 2 (granuleBits_ge c.tgx)
  have align : zvaSize r ∣ pa.toNat := by
    rw [← Nat.dvd_mod_iff (Nat.dvd_trans dvd gran), kept,
      Nat.dvd_mod_iff (Nat.dvd_trans dvd gran), hDc.alignBits_toNat_n x _ pos]
    exact Nat.dvd_mul_left _ _
  have fit := block_fit dvd align i hi
  obtain ⟨bound, backed⟩ := hb.pageBacked _ _ cfg a hf alt mem _ _ _ _ ok
  unfold pageBase at bound backed
  have mm := (backed _ fit).2
  rw [show pa.toNat / 4096 * 4096 + (pa.toNat % 4096 + i) = pa.toNat + i by omega] at mm
  have sum : (pa + BitVec.ofNat 56 i).toNat = pa.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 56 by omega),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨hDc.slice_ne _ _ ?_, _, c, a, cfg, hf, hw, alt, mem, _, _, _, _, ok, ?_⟩
  · have huart : (Sail.BitVec.castWidth (m := 40)
        (ArmFull.Functions.ZeroExtend1 (m := 40) UART_BASE)).toNat = UART_BASE.toNat := by
      decide
    rw [sum, huart]
    intro eq
    simp [Translate.isMMIO, eq] at mm
  · rw [sum]; omega

/-- The DC ZVA store frame from `GapCtx`. -/
theorem zvaStoreFrame_of_gapCtx_backed {canon : InventoryWitnesses}
    [hDc : IsaWitness.ModelIface.Arch.S3DcTranslate.Facts]
    [hK : DcKit canon]
    {W : Footprint} {sX : State}
    (ram : DataMemoryBacked sX)
    (hzva : ∀ u, ExecInvW W sX u → ZeroBlockWellFormed u.regs) :
    ZvaStoreFrame W sX := by
  intro acc x u md t hu hd hr hnf i hi
  let va := Align_bits x (zvaSize u.regs)
  obtain ⟨c, sc, hz⟩ := dcZero_scope_backed (canon := canon) ram hu va acc hd
  obtain ⟨ad, v, hres, o, up, hag, _, _, _, hev, _⟩ :=
    hDc.translateAddress_cache sc (zvaSize u.regs)
  rw [hr] at hres
  cases hres
  cases o with
  | fault k l =>
    have code : md.fault.statuscode = k.code := hag.2.1
    have hnf' : (md.fault.statuscode != Fault.Fault_None) = false := hnf
    rw [code] at hnf'
    cases k <;> (simp only [FaultKind.code] at hnf'; exact absurd hnf' (by decide))
  | ok pa ats ng gp =>
    have hp : md.paddress.address.toNat = pa := hag.2.2.1
    subst pa
    obtain ⟨alt, hm, ho⟩ := hev.2.1 hz _ _ _ _ rfl
    have cfgX : cfgAt sX va = some c := (hu.1.1.2.2.2.2.1 va).symm.trans sc.cfg
    obtain ⟨alt0, mem, ok⟩ :=
      hK.takenInv_translate (accessOf acc true) hu.1.1.2.2.2.2.2 cfgX alt hm _ _ _ _ ho
    have hf : (accessOf acc true).fetch = false := by
      change (acc.acctype == AccessType.AccessType_IFETCH) = false
      rw [hz]; rfl
    have hw : (accessOf acc true).write = true := by
      change acc.write = true
      rcases sc.kind.2 with h | h | h
      · cases h.1.symm.trans hz
      · cases h.1.symm.trans hz
      · exact h.2
    exact zva_byte ram
      (hzva _ hu) (x := x) cfgX hf hw mem ok i hi

theorem zvaStoreFrame_of_gapCtx {canon : InventoryWitnesses}
    [hDc : IsaWitness.ModelIface.Arch.S3DcTranslate.Facts]
    (hReachInv : S3V2F.reachExec_execInv canon) [hK : DcKit canon]
    {W : Footprint} {sX : State} (hC : GapCtx canon W sX) :
    ZvaStoreFrame W sX :=
  zvaStoreFrame_of_gapCtx_backed (canon := canon)
    (dataMemoryBacked_of_gapCtx hReachInv hC)
    (fun _ hu => hK.zeroBlock_of_gapCtx hC hu)

/-- **S3 V2 `dcLeavesResV2_proved`**: cache translation contracts + DC ZVA store frame. -/
theorem dcLeavesResV2_proved {canon : InventoryWitnesses}
    [hDc : IsaWitness.ModelIface.Arch.S3DcTranslate.Facts]
    (hReachInv : S3V2F.reachExec_execInv canon) [hK : DcKit canon] :
    S3V2F.dcLeavesResV2_proved canon := by
  intro W sX hC
  exact ⟨dcTranslate_contract hReachInv hC, dcZeroTranslate_contract hReachInv hC,
    zvaStoreFrame_of_gapCtx hReachInv hC⟩

end

end IsaWitness.Cycle.Proof.S3V2.DcClosed
