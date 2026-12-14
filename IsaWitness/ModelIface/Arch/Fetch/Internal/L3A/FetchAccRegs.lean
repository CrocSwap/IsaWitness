/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Fetch.FetchTransport
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreUnaligned
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.MpamIFetch

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem IsaWitness.Std.Regime

namespace IsaWitness.ModelIface.Arch.L3A
set_option autoImplicit false
private theorem drawAccess (l : ChoiceLabel) (s : State) :
    ∃ a, undefined_AccessDescriptor l () s = .ok a s := by
  simp only [undefined_AccessDescriptor, undefined_AccessType, undefined_SecurityState,
    undefined_MemAtomicOp, undefined_CacheOp, undefined_CacheOpScope, undefined_CacheType,
    undefined_VARange, undefined_MPAMinfo, undefined_PARTIDspaceType,
    internal_pick_at, PreSail.internal_pick_at, bind, EStateM.bind, undefined_bool_at,
    PreSail.undefined_bool_at, undefined_bitvector_at, PreSail.undefined_bitvector_at,
    PreSail.chooseAt, pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get]
  exact ⟨_, rfl⟩

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
variable [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts]

omit [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] in
private theorem ifetchAcc_scoped {s : State} (hel : s.regs.PSTATE.EL = EL0)
    (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hn : s.regs.PSTATE.nRW = 0#1) (valid : SecurityEncodingValid s.regs)
    (nonsecure : security0 s.regs = .SS_NonSecure) :
    ∃ a, ifetchAcc s = some a ∧
      a.el = EL0 ∧ a.ss = .SS_NonSecure ∧ a.acctype = .AccessType_IFETCH ∧
      (a.transactional = false ∧ a.nonfault = false ∧ a.firstfault = false ∧
        a.ls64 = false ∧ a.tagaccess = false ∧ a.a32lsmd = false) ∧
      accessOf a true = fetchAccess := by
  let t := bumpState 769 s
  let u := security0State t
  have ht : t.regs = s.regs := bump_regs _ _
  have hu : u.regs = s.regs := by
    change (security0State t).regs = _
    rw [security0State_eq t (ht.symm ▸ h32)]
    exact (skipState_regs _ _).trans ht
  have sec : SecurityStateAtEL EL0 t = .ok .SS_NonSecure u := by
    rw [securityStateAtEL0_run t (ht.symm ▸ h32) (ht.symm ▸ valid), ht, nonsecure]
  have mpam : GenMPAMcurEL .AccessType_IFETCH u =
      .ok (mpamIFetch0 s.regs) (skipState (mpamIFetch0Sites s.regs) u) := by
    unfold GenMPAMcurEL
    have read : (readReg Register.PSTATE : SailM ProcState) u = .ok s.regs.PSTATE u := by
      change EStateM.Result.ok u.regs.PSTATE u = _; rw [hu]
    simp only [bind, EStateM.bind, read, hel,
      IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts.genMpamIFetch_run
        _ h32 h64 u hu valid hn]
  obtain ⟨sample, draw⟩ := drawAccess (nextLabel 769 s) t
  have read : (readReg Register.PSTATE : SailM ProcState) t = .ok s.regs.PSTATE t := by
    change EStateM.Result.ok t.regs.PSTATE t = _; rw [ht]
  unfold ifetchAcc runVal CreateAccDescIFetch NewAccDesc
  simp only [bind, EStateM.bind, occLabel_run, show bumpState 769 s = t from rfl, draw,
    read, hel, sec, mpam, pure, EStateM.pure]
  exact ⟨_, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem fetchAcc_of_scope {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (desc : ifetchAcc s = some acc) (scope : InScope t va acc c) :
    ∃ a, ifetchAcc t = some a ∧ accessOf a true = accessOf acc true ∧ InScope t va a c := by
  obtain ⟨valid, ns⟩ := scope_security scope
  obtain ⟨a, actual, he, hs, hk, hp, hf⟩ := ifetchAcc_scoped scope.execEL0 scope.noA32 scope.aa64el0
    scope.aarch64 valid ns
  obtain ⟨found, _, _, rfl, _, access, _, _⟩ := ifetchAcc_run desc
  have kind : found.acctype = .AccessType_IFETCH := by
    have h := congrArg Access.fetch access
    change (found.acctype == .AccessType_IFETCH) = true at h
    cases typ : found.acctype
    all_goals first | rfl | (rw [typ] at h; change false = true at h; contradiction)
  refine ⟨a, actual, hf.trans access.symm, ?_⟩
  exact { scope with
    el0 := he
    nonsecure := hs
    kind := .inr (.inl hk)
    plain := hp
    s1on := by rw [hk, ← kind]; exact scope.s1on
    curSS := by rw [hs, ← scope.nonsecure]; exact scope.curSS
    descMem := by rw [hf, ← access]; exact scope.descMem }

/-- Register equality fixes the translation access even when the oracle
draws for the unused fields of NewAccDesc differ. -/
theorem ifetch_access_of_regs {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (sc : InScope s va acc c) (regs : t.regs = s.regs) :
    (ifetchAcc t).map (fun a => accessOf a true) =
      (ifetchAcc s).map (fun a => accessOf a true) ∧
    (ifetchAcc t).map (fun a => accessOf a true) = some fetchAccess := by
  obtain ⟨valid, ns⟩ := scope_security sc
  have get (u : State) (eq : u.regs = s.regs) :
      (ifetchAcc u).map (fun a => accessOf a true) = some fetchAccess := by
    obtain ⟨a, ha, _, _, _, _, h⟩ := ifetchAcc_scoped (s := u)
      (by rw [eq]; exact sc.execEL0) (by rw [eq]; exact sc.noA32)
      (by rw [eq]; exact sc.aa64el0) (by rw [eq]; exact sc.aarch64)
      (by rw [eq]; exact valid) (by rw [eq]; exact ns)
    rw [ha, Option.map_some]
    exact congrArg some h
  exact ⟨(get t regs).trans (get s rfl).symm, get t regs⟩

end IsaWitness.ModelIface.Arch.L3A
