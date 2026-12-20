/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.SupplyPred

@[expose] public noncomputable section
/-!
# D2731: Core `Orig` leaf theorems for `AArch64_TranslateAddress`, `PhysMemRead`, `PhysMemWrite`

* `orig_translateAddress`: `Orig OEL0 OEL0 (AArch64_TranslateAddress va acc aligned size)` for
  any in-scope EL0 access (`GPR`, `IFETCH`, `ASIMD`), transporting across `Side` via
  `translateAddress_side_origins` and preserving `TakenMem` via `takenMem_applyUpdate`.
* `orig_physMemRead_el0`: `PhysMemRead` on `IsEl0ReadByte s` bytes preserves `OEL0` and logs
  only `ClsTouchesEl0 s` events (with `GIC_BASE` excluded by `OriginControls.noGICData`).
* `orig_physMemWrite_el0`: `PhysMemWrite` (non-TTW) on `OkWritePage s ∧ IsEl0ReadByte s` bytes
  preserves `OEL0` (including `TakenMem s` via `takenMem_applyEvent_el0`) and logs only
  `ClsTouchesEl0 s` events.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.Translate
open IsaWitness.Std.Cycle
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.Thread
open IsaWitness.ModelIface.Arch.Interface.OriginsSupply

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
set_option autoImplicit false

/-- An `AccessDescriptor` is an in-scope plain EL0 access (`GPR`, `IFETCH`, or `ASIMD`). -/
def AccInScopeV2 (acc : AccessDescriptor) : Prop :=
  acc.el = EL0 ∧ acc.ss = SecurityState.SS_NonSecure ∧
  OriginTranslateKind acc.acctype ∧
  acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
  acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false

/-- `InGuardedPage` is not in `inOriginBankBool`, so `RegsAfter` preserves `OriginRegsEq`. -/
theorem originRegsEq_set_inGuardedPage {r0 r1 : Regs} (h : OriginRegsEq r0 r1) (b : Bool) :
    OriginRegsEq r0 (Register.InGuardedPage.set b r1) where
  el := h.el; nrw := h.nrw; feat := h.feat; variant := h.variant
  b64 := h.b64; b128 := h.b128; b32 := h.b32; b2 := h.b2
  bInt := h.bInt; bSignal := h.bSignal; edscr_hde := h.edscr_hde
  bBool reg hreg := by
    cases reg <;> first | exact Bool.noConfusion hreg | exact h.bBool _ hreg

theorem originRegsEq_of_regsAfter {r0 : Regs} {u t : State} {acc : AccessDescriptor} {r : Result}
    (h : OriginRegsEq r0 u.regs) (hra : RegsAfter acc r u t) : OriginRegsEq r0 t.regs := by
  unfold RegsAfter at hra
  split at hra
  · split at hra
    · rw [hra]; exact originRegsEq_set_inGuardedPage h _
    · rw [hra]; exact h
  · rw [hra]; exact h

/-- `TTWWritesInWalk {u with mem := m_ref} d` transports back to `TTWWritesInWalk s d`
under `TakenMem s m_ref` and `cfgAt` agreement. -/
theorem ttwWritesInWalk_of_takenMem {s u : State} {m_ref : Mem}
    {d : List Sail.ConcurrencyInterfaceV1.Event}
    (hinv : TakenMem s m_ref) (hcfg : ∀ va, cfgAt {u with mem := m_ref} va = cfgAt s va)
    (httw : TTWWritesInWalk {u with mem := m_ref} d) :
    TTWWritesInWalk s d := by
  intro e he
  have h1 := httw e he
  cases e with
  | memWrite pa n va kd v tag =>
    cases kd with
    | AK_ttw _ =>
      cases v with
      | none => trivial
      | some val =>
        intro a hlo hhi
        have hw : IsWalkByte {u with mem := m_ref} a := h1 a hlo hhi
        obtain ⟨y, c, desc, hc, hdesc, hdlo, hdhi⟩ := hw
        have hc' : cfgAt s y = some c := by rwa [hcfg y] at hc
        have hdesc' : desc ∈ (translate c (memOf {s with mem := m_ref}) ⟨false, true, false, true⟩ y).reads := hdesc
        rw [takenInv_reads_eq hinv hc'] at hdesc'
        exact ⟨y, c, desc, hc', hdesc', hdlo, hdhi⟩
    | _ => trivial
  | _ => trivial

/-- `AArch64_TranslateAddress` satisfies `Orig OEL0 OEL0` for any in-scope EL0 access. -/
theorem orig_translateAddress (hTE : SupplyTranslateEquiv) (va : BitVec 64) (acc : AccessDescriptor)
    (aligned : Bool) (size : Int) (hacc : AccInScopeV2 acc) :
    Orig OEL0 OEL0 (AArch64_TranslateAddress va acc aligned size) := by
  refine ⟨(translateAddress_sideSync va acc aligned size).1, fun s m_ref u hu hside => ?_⟩
  obtain ⟨hctrl, hdis, hregs, hinv⟩ := hu
  obtain ⟨c, hc⟩ := hctrl.cfgAll va
  have hscope : SupplyScopeV2 {u with mem := m_ref} va acc c :=
    supplyScopeV2_of_originInScope (hctrl.inScope u m_ref va acc c hregs hinv hc hacc.1 hacc.2.1 hacc.2.2.1 hacc.2.2.2)
  obtain ⟨ad, t_ref, alt, hrun_ref, hsync, hnev_eq, hm_replay, halt, _, hra, hm_upd, hcls, httw⟩ :=
    translateAddress_side_origins hTE (s := s) hscope hside
  have hcfg_same : ∀ x, cfgAt {u with mem := m_ref} x = cfgAt s x := hctrl.cfgSame {u with mem := m_ref} hregs
  have httw_s : TTWWritesInWalk s (newEvents u (AArch64_TranslateAddress va acc aligned size u)) :=
    ttwWritesInWalk_of_takenMem hinv hcfg_same httw
  have hregs' : OriginRegsEq s.regs t_ref.regs := originRegsEq_of_regsAfter hregs hra
  have hinv' : TakenMem s t_ref.mem := by
    rw [hm_upd]
    exact takenMem_applyUpdate hinv hc halt (fun x c' hc' => hctrl.cfgUniform x va c' c hc' hc)
  refine ⟨⟨hcls, httw_s⟩, ?_, ?_⟩
  · intro a t ht
    rw [hsync] at ht
    dsimp only [withMem] at ht
    simp only [EStateM.Result.ok.injEq] at ht
    rcases ht with ⟨rfl, rfl⟩
    rw [← hm_replay]
    exact ⟨hctrl, hdis, hregs', hinv'⟩
  · intro _
    rw [hsync]; dsimp only [withMem, finSt]
    exact oel0_idle ⟨hctrl, hdis, hregs', hinv'⟩

/-- Helper: extract the top 40 bits of a 56-bit PA matching `GIC_BASE` implies `pa.toNat >>> 16 = GIC_BASE.toNat`. -/
theorem pa_shift16_of_gic_eq (paddress : BitVec 56)
    (h : ((Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb paddress
           (Sail.Int.toNatChecked (((Sail.BitVec.length paddress) -i 1))) 16)) ==
         (Sail.BitVec.castWidth (m := 40) (ZeroExtend1
           (m := (Sail.Int.toNatChecked ((((56 -i 1) -i 16) +i 1)))) GIC_BASE))) = true) :
    paddress.toNat >>> 16 = GIC_BASE.toNat := by
  have h1 : paddress.toNat < 2 ^ 56 := paddress.isLt
  have h2 : paddress.toNat >>> 16 < 2 ^ 40 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have h3 : GIC_BASE.toNat < 2 ^ 40 := by decide
  simp only [beq_iff_eq] at h
  have hto := congrArg BitVec.toNat h
  change (paddress.toNat >>> 16) % 2 ^ 40 = GIC_BASE.toNat % 2 ^ 40 at hto
  rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3] at hto
  exact hto

/-- `sail_mem_read` on `IsEl0ReadByte s` bytes preserves `OEL0` and logs `ClsTouchesEl0 s`. -/
theorem orig_memRead_el0 {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak)
    (hs : State)
    (hbytes : ∀ a, req.pa.toNat ≤ a → a < req.pa.toNat + n → IsEl0ReadByte hs a) :
    Orig (fun s m u => s = hs ∧ OEL0 s m u) OEL0 (PreSail.sail_mem_read req : M _) := by
  refine ⟨mr_memRead req, fun s m u hu _ => ?_⟩
  rcases hu with ⟨rfl, ho⟩
  let ev : Sail.ConcurrencyInterfaceV1.Event :=
    .memRead req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.tag
  have hnev : newEvents u ((PreSail.sail_mem_read req : M _) u) = [ev] := by
    obtain ⟨d, e, _⟩ := mr_memRead req u
    rw [newEvents_of e]
    let x1 : St := {u with events := u.events.push ev}
    have unf : (PreSail.sail_mem_read req : M _) u =
        ((PreSail.logEvent ev : M Unit) >>= fun _ =>
          (PreSail.readBytes (ue := ArmFull.exception) n req.pa.toNat : M _) >>=
            fun v => pure (.Ok v)) u := rfl
    rw [unf, bind_ok (rfl : (PreSail.logEvent ev : M Unit) u = .ok () x1)] at e
    rcases PreSail.readBytes_state (ue := ArmFull.exception) n req.pa.toNat x1 with
      ⟨v, hv⟩ | ⟨er, herr⟩
    · rw [bind_ok hv] at e; have : x1.events.toList = u.events.toList ++ d := e; simpa [x1] using this.symm
    · rw [bind_err herr] at e; have : x1.events.toList = u.events.toList ++ d := e; simpa [x1] using this.symm
  have hregs : (finSt ((PreSail.sail_mem_read req : M _) u)).regs = u.regs := by
    let x1 : St := {u with events := u.events.push ev}
    have unf : (PreSail.sail_mem_read req : M _) u =
        ((PreSail.logEvent ev : M Unit) >>= fun _ =>
          (PreSail.readBytes (ue := ArmFull.exception) n req.pa.toNat : M _) >>=
            fun v => pure (.Ok v)) u := rfl
    rw [unf, bind_ok (rfl : (PreSail.logEvent ev : M Unit) u = .ok () x1)]
    rcases PreSail.readBytes_state (ue := ArmFull.exception) n req.pa.toNat x1 with
      ⟨v, hv⟩ | ⟨er, herr⟩
    · rw [bind_ok hv]; rfl
    · rw [bind_err herr]; rfl
  rw [hnev]
  refine ⟨⟨?_, ?_⟩, ?_, fun hid => by rw [hregs]; exact hid⟩
  · intro x hx a ht
    rcases List.mem_singleton.mp hx with rfl
    simp only [ev, Touches] at ht
    exact hbytes a ht.2.1 ht.2.2
  · intro e he
    rcases List.mem_singleton.mp he with rfl
    trivial
  · intro a t ht
    have htr : t.regs = u.regs := by have := hregs; rw [ht] at this; exact this
    change OEL0 s (applyEvent m ev) t
    change OEL0 s m t
    exact ors_EE s m u t ho htr

/-- `sail_mem_write` (non-TTW) on `OkWritePage s ∧ IsEl0ReadByte s` bytes preserves `OEL0`
and logs `ClsTouchesEl0 s ∧ TTWWritesInWalk s`. -/
theorem orig_memWrite_el0 {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_write_request n vasize (BitVec pa_size) ts Arch.arch_ak)
    (hs : State)
    (hnonTTW : ∀ u, req.access_kind ≠ .AK_ttw u)
    (hbytes : ∀ a, req.pa.toNat ≤ a → a < req.pa.toNat + n → OkWritePage hs a ∧ IsEl0ReadByte hs a) :
    Orig (fun s m u => s = hs ∧ OEL0 s m u) OEL0 (PreSail.sail_mem_write req : M _) := by
  refine ⟨mr_memWrite req, fun s m u hu _ => ?_⟩
  rcases hu with ⟨rfl, ho⟩
  let ev : Sail.ConcurrencyInterfaceV1.Event :=
    .memWrite req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.value req.tag
  have hnev : newEvents u ((PreSail.sail_mem_write req : M _) u) = [ev] := by
    obtain ⟨d, e, _⟩ := mr_memWrite req u
    rw [newEvents_of e]
    unfold PreSail.sail_mem_write at e
    cases hv : req.value with
    | none =>
      simp [hv, PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
        bind, EStateM.bind, pure, EStateM.pure, finSt] at e
      simpa [ev, hv] using e.symm
    | some v =>
      simp only [hv, PreSail.logEvent, PreSail.writeBytes, modify, modifyGet,
        MonadStateOf.modifyGet, EStateM.modifyGet, bind, EStateM.bind] at e
      rw [forM_insert] at e
      simp [pure, EStateM.pure, finSt] at e
      simpa [ev, hv] using e.symm
  have hregs : (finSt ((PreSail.sail_mem_write req : M _) u)).regs = u.regs := by
    unfold PreSail.sail_mem_write
    cases hv : req.value with
    | none => rfl
    | some v =>
      simp only [PreSail.logEvent, PreSail.writeBytes, modify, modifyGet,
        MonadStateOf.modifyGet, EStateM.modifyGet, bind, EStateM.bind]
      rw [forM_insert]; rfl
  rw [hnev]
  refine ⟨⟨?_, ?_⟩, ?_, fun hid => by rw [hregs]; exact hid⟩
  · intro x hx a ht
    rcases List.mem_singleton.mp hx with rfl
    simp only [ev, Touches] at ht
    exact (hbytes a ht.2.1 ht.2.2).2
  · intro e he
    rcases List.mem_singleton.mp he with rfl
    dsimp only [ev]
    cases hkd : req.access_kind with
    | AK_ttw u => exact absurd hkd (hnonTTW u)
    | _ => trivial
  · intro a t ht
    have htr : t.regs = u.regs := by have := hregs; rw [ht] at this; exact this
    change OEL0 s (applyEvent m ev) t
    have hinv' : TakenMem s (applyEvent m ev) := by
      apply takenMem_applyEvent_el0 ho.2.2.2 ho.2.1
      dsimp only [ev]
      cases req.value with
      | none => trivial
      | some val => exact hbytes
    exact ⟨ho.1, ho.2.1, originRegsEq_of_regs htr ho.2.2.1, hinv'⟩

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
