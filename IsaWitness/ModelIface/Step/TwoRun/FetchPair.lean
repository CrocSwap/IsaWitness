/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.MemReadPair
public import IsaWitness.ModelIface.Step.Fetch.Internal.FetchPrelude
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.S1TranslateQueries2
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.MPAM
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Walk.TranslateFrames
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.Translate
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.Devices
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.MPAM
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.S1TranslateQueries2

/-!
# `ModelIface.Step.TwoRun.FetchPair`: two-run pairing for `__FetchInstr` (D1678 b1)

Discharges the model-level two-run obligation for AArch64 EL0 instruction fetch
`__FetchInstr s.regs._PC` at a public, 4-byte-aligned `_PC` on backed public code memory
(normal-return instruction fetch, reusing `MemReadPair` + `walkLeak_of_releaseControls` +
`Checked` from `Leak.Walk`).

Proves `fetchInstr_pair`: both runs return the exact same `(.__A64, word)`, append event deltas
with equal `eraseValue`-erased lists, preserve `choiceState`, keep `choiceOcc` equal, apply the
same `applyUpdate c.ee _ upd` to memory, and update only the 3 constant/public registers
`BTypeCompatible := false`, `__InstructionStep := false`, and `InGuardedPage := gp` (identical in
both runs).
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Leak
open IsaWitness.Std.UserView IsaWitness.Std.Regime
namespace IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option linter.unusedSectionVars false

variable [hSF : IsaWitness.ModelIface.Step.StepFacts]

/-! ## Local helpers for walk reads and `applyUpdate` -/

private theorem walkFrom_ok_mem_reads (c : Cfg) (m : PhysMem) (va : BitVec 64) :
    ∀ fuel level base t lvl a d tp,
      (c.walkFrom m va fuel level base t).2 = .ok (lvl, a, d, tp) →
      a ∈ (c.walkFrom m va fuel level base t).1
  | 0, _, _, _, _, _, _, _, h => by cases h
  | fuel + 1, level, base, t, lvl, a, d, tp, h => by
    unfold Cfg.walkFrom at h ⊢
    dsimp only at h ⊢
    split at h
    · cases h
    · rename_i hoor
      simp only [hoor]
      split at h
      · cases h
      · rename_i h0
        simp only [h0]
        split at h
        · rename_i h1
          simp only [h1]
          exact List.mem_cons_of_mem _ (walkFrom_ok_mem_reads c m va fuel (level + 1) _ _ lvl a d
            tp h)
        · rename_i h1
          simp only [h1]
          split at h
          · split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · cases h
                · split at h
                  · cases h
                  · cases h
                    exact List.mem_cons_self ..
          · cases h

private theorem translate_alt_update_addr_mem (c : Cfg) (m : PhysMem) (acc : Access)
    (va : BitVec 64) {alt : Alt} (halt : alt ∈ (translate c m acc va).alts) {u : LeafUpdate}
    (hu : alt.update = some u) : u.addr ∈ (translate c m acc va).reads := by
  unfold translate at halt ⊢
  split at halt
  · simp only [List.mem_singleton] at halt; subst halt; cases hu
  · rename_i hbad
    simp only [hbad]
    dsimp only at halt ⊢
    generalize hw : c.walkFrom m va 4 c.startLevel c.tableBase0 {} = res at halt ⊢
    rcases res with ⟨reads, w⟩
    cases w with
    | error e =>
      simp only [List.mem_singleton] at halt; subst halt; cases hu
    | ok leaf =>
      rcases leaf with ⟨level, a, d, tp⟩
      have hmem : a ∈ reads := by
        have := walkFrom_ok_mem_reads c m va 4 c.startLevel c.tableBase0 {} level a d tp
          (by rw [hw])
        simpa only [hw] using this
      have ha : u.addr = a := by
        have hlu : ∀ af db, leafUpdate a d af db = some u → u.addr = a := by
          intro af db h
          unfold leafUpdate at h
          dsimp only at h
          let n1 : BitVec 64 := if af then d ||| (1#64 <<< 10) else d
          let n2 : BitVec 64 := if db then n1 &&& ~~~(1#64 <<< 7) else n1
          have h' : (if (n2 != d) = true then some { addr := a, old := d, new := n2 } else none) =
              some u := h
          by_cases hne : (n2 != d) = true
          · simp only [hne, ↓reduceIte, Option.some.injEq] at h'
            subst h'; rfl
          · simp only [hne] at h'; cases h'
        have hfl : ∀ k, alt ∈
            ((if c.ha && !d.toNat.testBit 10 then [false, true] else [false]).flatMap
            fun af => (if k == FaultKind.alignment && (c.dbmWritable d.toNat && acc.write) then
              [false, true] else [false]).map fun db =>
              { outcome := Outcome.fault k level, update := leafUpdate a d af db : Alt }) →
            u.addr = a := by
          intro k hm
          simp only [List.mem_flatMap, List.mem_map] at hm
          obtain ⟨af, _, db, _, heq⟩ := hm
          subst heq; exact hlu af db hu
        dsimp only at halt
        by_cases h1 : (!acc.fetch && (c.attrs acc d.toNat).device && !acc.aligned) = true
        · rw [ite_eq_left h1] at halt; exact hfl .alignment halt
        · rw [ite_eq_right h1] at halt
          by_cases h2 :
              (acc.fetch && (c.attrs acc d.toNat).device && (c.el0Perms tp d.toNat).x) = true
          · rw [ite_eq_left h2] at halt
            rcases List.mem_append.mp halt with hm | hm
            · exact hfl .permission hm
            · cases List.mem_singleton.mp hm; exact hlu _ _ hu
          · rw [ite_eq_right h2] at halt
            by_cases h3 : ((if acc.fetch = true then !(c.el0Perms tp d.toNat).x
                else acc.read && !(c.el0Perms tp d.toNat).r ||
                  acc.write && !(c.el0Perms tp d.toNat).w) = true)
            · rw [ite_eq_left h3] at halt; exact hfl .permission halt
            · rw [ite_eq_right h3] at halt
              cases List.mem_singleton.mp halt; exact hlu _ _ hu
      rw [ha]
      exact hmem

private theorem readBytes_mem_of_memAccesses {evs : List Event} {R : Translate.Result}
    {u : Option LeafUpdate} (hacc : memAccesses evs = accessesOf R u)
    (hu : ∀ x, u = some x → x.addr ∈ R.reads) {pa : Nat}
    (hpa : pa ∈ evs.flatMap readBytes) : ∃ a ∈ R.reads, ∃ i < 8, pa = a + i := by
  rw [List.mem_flatMap] at hpa
  obtain ⟨e, he, hp⟩ := hpa
  cases e with
  | memRead addr n va ak tag =>
    simp only [readBytes, List.mem_range'] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    have hm : (false, addr, n) ∈ memAccesses evs := by
      unfold memAccesses
      rw [List.mem_filterMap]
      exact ⟨.memRead addr n va ak tag, he, rfl⟩
    rw [hacc] at hm
    unfold accessesOf at hm
    rw [List.mem_append] at hm
    rcases hm with hm | hm
    · rw [List.mem_map] at hm
      obtain ⟨a, ha, heq⟩ := hm
      cases heq
      exact ⟨addr, ha, i, hi, by omega⟩
    · cases hu' : u with
      | none => rw [hu'] at hm; simp at hm
      | some x =>
        rw [hu'] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
          Bool.false_eq_true, false_and, or_false] at hm
        obtain ⟨_, rfl, rfl⟩ := hm
        exact ⟨x.addr, hu x hu', i, hi, by omega⟩
  | _ => simp [readBytes] at hp

private theorem applyUpdate_get?_agree_raw (ee : Bool)
    {m₁ m₂ : Std.ExtHashMap Nat (BitVec 8)} {a : Nat}
    (h : m₁.get? a = m₂.get? a) (upd : Option LeafUpdate) :
    (applyUpdate ee m₁ upd).get? a = (applyUpdate ee m₂ upd).get? a := by
  cases upd with
  | none => exact h
  | some u =>
    unfold applyUpdate
    have hfold : ∀ (l : List Nat) (x y : Std.ExtHashMap Nat (BitVec 8)),
        x.get? a = y.get? a →
        (l.foldl (fun m i => m.insert (u.addr + i)
          (BitVec.ofNat 8 (u.new.toNat >>> (8 * (if ee then 7 - i else i))))) x).get? a =
        (l.foldl (fun m i => m.insert (u.addr + i)
          (BitVec.ofNat 8 (u.new.toNat >>> (8 * (if ee then 7 - i else i))))) y).get? a := by
      intro l
      induction l with
      | nil => intro x y hxy; exact hxy
      | cons i tl ih =>
        intro x y hxy
        apply ih
        simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
        split
        · rfl
        · simpa only [Std.ExtHashMap.get?_eq_getElem?] using hxy
    exact hfold (List.range 8) m₁ m₂ h

/-! ## Public-memory `readBytes` / `PhysMemRead` pairing (equal value + equal event) -/

private theorem readBytes_pair : ∀ (n addr : Nat) (s₁ s₂ : State),
    (∀ i < n, ∃ b, s₁.mem.get? (addr + i) = some b ∧ s₂.mem.get? (addr + i) = some b) →
    ∃ v, (PreSail.readBytes n addr : SailM (BitVec (8 * n) × Option Bool)) s₁ = .ok (v, none) s₁ ∧
      (PreSail.readBytes n addr : SailM (BitVec (8 * n) × Option Bool)) s₂ = .ok (v, none) s₂
  | 0, _, _, _, _ => ⟨default, rfl, rfl⟩
  | 1, addr, s₁, s₂, hp => by
    obtain ⟨b, hb₁, hb₂⟩ := hp 0 (by omega)
    simp only [Nat.add_zero] at hb₁ hb₂
    refine ⟨b, ?_, ?_⟩
    · simp only [PreSail.readBytes, PreSail.readByte, bind, EStateM.bind, get, getThe,
        MonadStateOf.get, EStateM.get, Std.ExtHashMap.get?_eq_getElem?, pure, EStateM.pure] at hb₁ ⊢
      rw [hb₁]; rfl
    · simp only [PreSail.readBytes, PreSail.readByte, bind, EStateM.bind, get, getThe,
        MonadStateOf.get, EStateM.get, Std.ExtHashMap.get?_eq_getElem?, pure, EStateM.pure] at hb₂ ⊢
      rw [hb₂]; rfl
  | n + 2, addr, s₁, s₂, hp => by
    obtain ⟨b, hb₁, hb₂⟩ := hp 0 (by omega)
    simp only [Nat.add_zero] at hb₁ hb₂
    obtain ⟨vs, hvs₁, hvs₂⟩ := readBytes_pair (n + 1) (addr + 1) s₁ s₂ (fun i hi => by
      have := hp (i + 1) (by omega)
      rwa [show addr + (i + 1) = addr + 1 + i by omega] at this)
    have hrb₁ : (PreSail.readByte addr : SailM (BitVec 8)) s₁ = .ok b s₁ := by
      simp only [PreSail.readByte, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
        pure, Std.ExtHashMap.get?_eq_getElem?] at hb₁ ⊢
      rw [hb₁]; rfl
    have hrb₂ : (PreSail.readByte addr : SailM (BitVec 8)) s₂ = .ok b s₂ := by
      simp only [PreSail.readByte, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
        pure, Std.ExtHashMap.get?_eq_getElem?] at hb₂ ⊢
      rw [hb₂]; rfl
    exact ⟨(by omega : 8 * (n + 1) + 8 = 8 * (n + 2)) ▸ vs.append b, by
      simp only [PreSail.readBytes, bind, EStateM.bind, hrb₁, hvs₁, pure, EStateM.pure], by
      simp only [PreSail.readBytes, bind, EStateM.bind, hrb₂, hvs₂, pure, EStateM.pure]⟩

private theorem physMemRead_pair {ad : AddressDescriptor} {n : Nat} {acc : AccessDescriptor}
    {t₁ t₂ : State} (reg : isMMIO ad.paddress.address.toNat = false)
    (hp : ∀ i < n, ∃ b, t₁.mem.get? (ad.paddress.address.toNat + i) = some b ∧
      t₂.mem.get? (ad.paddress.address.toNat + i) = some b) :
    ∃ r,
      PhysMemRead ad n acc none t₁ = .ok r
        { t₁ with events := t₁.events.push (.memRead ad.paddress.address.toNat n
          (some ad.vaddress.toNat) (AccessDescriptor_to_Access_kind acc) false) } ∧
      PhysMemRead ad n acc none t₂ = .ok r
        { t₂ with events := t₂.events.push (.memRead ad.paddress.address.toNat n
          (some ad.vaddress.toNat) (AccessDescriptor_to_Access_kind acc) false) } ∧
      IsFault__2 r.1 = false := by
  obtain ⟨gic, uart⟩ := Bool.or_eq_false_iff.mp reg
  have hG0 : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false :=
    slice_ne _ _ (beq_eq_false_iff_ne.mp gic)
  have hG : ((n ≥b 4) && (Sail.BitVec.castWidth (m := 40)
      (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE))) = false := by
    rw [hG0, Bool.and_false]
  have hU : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false :=
    slice_ne _ _ (beq_eq_false_iff_ne.mp uart)
  let ev : Event := .memRead ad.paddress.address.toNat n (some ad.vaddress.toNat)
    (AccessDescriptor_to_Access_kind acc) false
  obtain ⟨v, hv₁, hv₂⟩ := readBytes_pair n ad.paddress.address.toNat
    { t₁ with events := t₁.events.push ev } { t₂ with events := t₂.events.push ev } hp
  have hstep : ∀ (t : State),
      (PreSail.readBytes n ad.paddress.address.toNat : SailM (BitVec (8 * n) × Option Bool))
        { t with events := t.events.push ev } = .ok (v, none)
        { t with events := t.events.push ev } →
      PhysMemRead ad n acc none t = .ok (CreatePhysMemRetStatus .Fault_None, v)
        { t with events := t.events.push ev } := by
    intro t hv
    have hpmr : Runs (PhysMemRead ad n acc none) t (fun r t' =>
        r = (CreatePhysMemRetStatus .Fault_None, v) ∧
        t' = { t with events := t.events.push ev }) := by
      unfold PhysMemRead
      dsimp only
      refine Runs.ite (fun hc => absurd (hG.symm.trans hc) Bool.false_ne_true) (fun _ => ?_)
      refine Runs.ite (fun hc => absurd (hU.symm.trans hc) Bool.false_ne_true) (fun _ => ?_)
      have hrun : (PreSail.sail_mem_read (read_request acc none n ad.vaddress ad.paddress.address) :
          SailM (Sail.Result ((BitVec (8 * n)) × Option Bool) Fault)) t =
          .ok (Sail.Result.Ok (v, none)) { t with events := t.events.push ev } := by
        unfold PreSail.sail_mem_read
        simp only [bind, EStateM.bind, PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet,
          EStateM.modifyGet, read_request, Option.map_some]
        rw [hv]; rfl
      exact Runs.bind ⟨_, _, hrun, Runs.pure ⟨rfl, rfl⟩⟩
    obtain ⟨r, t', hok, rfl, rfl⟩ := hpmr
    exact hok
  exact ⟨(CreatePhysMemRetStatus .Fault_None, v), hstep t₁ hv₁, hstep t₂ hv₂, rfl⟩

/-! ## `Checked` pairing for `CreateAccDescIFetch` and `CheckSoftwareStep` -/

private theorem genMpamIfetch (el : BitVec 2) :
    Checked (_root_.ArmFull.Functions.GenMPAMatEL .AccessType_IFETCH el) := by
  unfold _root_.ArmFull.Functions.GenMPAMatEL
  refine checkedRunE (checkedBindE ?_ (fun _ => ?_))
  · exact checkedBindE (checkedLiftE (pairedOccLabel 768))
      (fun label => checkedLiftE (checkedUnknownVector label 2))
  · refine checkedBindE (checkedLiftE (C6WalkQueryLeaf.ArmFull.Functions.SecurityStateAtEL el)) ?_
    intro security
    let pspace := PARTIDspaceFromSS security
    refine checkedBindE ?_ fun w1 => ?_
    · split
      · exact checkedBindE (checkedLiftE (C6WalkQueryLeaf.ArmFull.Functions.MPAMisEnabled ()))
          (fun _ => checkedPureE _)
      · exact checkedPureE _
    · split
      · exact checkedLiftE (C6WalkQueryLeaf.ArmFull.Functions.DefaultMPAMinfo pspace)
      · refine checkedBindE (checkedLiftE (C6WalkQueryLeaf.ArmFull.Functions.UsingAArch32 ()))
          fun w3 => ?_
        refine checkedBindE ?_ fun pair => ?_
        · split
          · refine checkedPstateBindE (fun _ => rfl) fun p => ?_
            exact checkedBindE (checkedLiftE (C6WalkQueryLeaf.ArmFull.Functions.ELFromM32 p.M))
              fun _ => checkedPureE _
          · exact checkedPureE _
        · rcases pair with ⟨mpamEL, validEL⟩
          refine checkedBindE (checkedPureE (true, false)) fun flags => ?_
          rcases flags with ⟨InD, InSM⟩
          dsimp (config := { zeta := false, zetaDelta := false }) only
          by_cases hval : (!validEL) = true
          · rw [ite_eq_left hval]
            exact checkedLiftE (C6WalkQueryLeaf.ArmFull.Functions.DefaultMPAMinfo pspace)
          · rw [ite_eq_right hval]
            refine checkedBindE ?_ fun w26 => ?_
            · refine checkedBindE (checkedLiftE (C6WalkQueryLeaf.ArmFull.Functions.HaveRME ()))
                fun b => ?_
              split
              · exact checkedBindE (checkedLiftE (checkedRegRead Register.MPAMIDR_EL1
                  (fun h => (congrArg Register.MPAMIDR_EL1.get h).symm))) fun _ => checkedPureE _
              · exact checkedPureE _
            · refine checkedBindE ?_ fun pspace => ?_
              · split
                · exact checkedLiftE
                    (C6WalkQueryLeaf.ArmFull.Functions.AltPARTIDspace mpamEL security _)
                · exact checkedPureE _
              · refine checkedBindE ?_ fun w30 => ?_
                · refine checkedBindE
                    (checkedLiftE (C6WalkQueryLeaf.ArmFull.Functions.HaveMPAMv0p1Ext ()))
                    fun b => ?_
                  split
                  · exact checkedBindE (checkedLiftE (checkedRegRead Register.MPAMIDR_EL1
                      (fun h => (congrArg Register.MPAMIDR_EL1.get h).symm)))
                      fun _ => checkedPureE _
                  · exact checkedPureE _
                · refine checkedBindE ?_ fun pspace => ?_
                  · split
                    · refine checkedBindE ?_ fun _ => checkedPureE _
                      refine checkedBindE
                        (checkedLiftE (C6WalkQueryLeaf.ArmFull.Functions.MPAM3_EL3_read ()))
                        fun _ => checkedBindE (checkedPureE _) fun _ => checkedPureE _
                    · exact checkedPureE _
                  · refine checkedBindE ?_ fun w37 => ?_
                    · refine checkedBindE
                        (checkedLiftE (C6WalkQueryLeaf.ArmFull.Functions.HaveMPAMv0p1Ext ()))
                        fun b => ?_
                      have hjp : ∀ x : Bool, CheckedE (if x = true then do
                          let w36 ← liftM (readReg Register.MPAMIDR_EL1)
                          pure (_get_MPAMIDR_EL1_Type_HAS_SDEFLT w36 == 1#1)
                        else pure false : SailME MPAMinfo Bool) := fun x => by
                        split
                        · exact checkedBindE (checkedLiftE (checkedRegRead Register.MPAMIDR_EL1
                            (fun h => (congrArg Register.MPAMIDR_EL1.get h).symm)))
                            fun _ => checkedPureE _
                        · exact checkedPureE _
                      split
                      · exact checkedBindE (checkedPureE true) hjp
                      · exact checkedBindE
                          (checkedLiftE (C6WalkQueryLeaf.ArmFull.Functions.HaveMPAMv1p1Ext ())) hjp
                    · have hfin : ∀ _ : Unit, CheckedE (do
                          let w41 ← liftM (MPAMisEnabled ())
                          if (!w41) = true then liftM (DefaultMPAMinfo pspace)
                          else liftM (genMPAM mpamEL InD InSM pspace)
                          : SailME MPAMinfo MPAMinfo) := fun _ =>
                        checkedBindE
                          (checkedLiftE (C6WalkQueryLeaf.ArmFull.Functions.MPAMisEnabled ()))
                          fun w41 => by
                          split
                          · exact checkedLiftE
                              (C6WalkQueryLeaf.ArmFull.Functions.DefaultMPAMinfo pspace)
                          · exact checkedLiftE
                              (C6WalkQueryLeaf.ArmFull.Functions.genMPAM mpamEL InD InSM pspace)
                      split
                      · refine checkedBindE ?_ hfin
                        refine checkedBindE ?_ fun w39 => ?_
                        · refine checkedBindE
                            (checkedLiftE (C6WalkQueryLeaf.ArmFull.Functions.MPAM3_EL3_read ()))
                            fun _ => checkedBindE (checkedPureE _) fun _ => checkedPureE _
                        · split
                          · exact checkedBindE
                              (checkedLiftE
                                (C6WalkQueryLeaf.ArmFull.Functions.DefaultMPAMinfo pspace))
                              fun x => pairedPure _
                          · exact checkedPureE ()
                      · exact hfin ()

private theorem checkedCreateAccDescIFetch : Checked (CreateAccDescIFetch ()) :=
  checkedNewDescriptorFromQueries .AccessType_IFETCH
    C6WalkQueryLeaf.ArmFull.Functions.SecurityStateAtEL
    (checkedCurrentMPAM .AccessType_IFETCH genMpamIfetch)

private theorem userContentRegsEq_set_btype {r₁ r₂ : Regs} (h : UserContentRegsEq r₁ r₂)
    (b : Bool) :
    UserContentRegsEq (Register.BTypeCompatible.set b r₁) (Register.BTypeCompatible.set b r₂) := by
  unfold UserContentRegsEq at h ⊢
  have hcomm : userContentOf (Register.BTypeCompatible.set b r₁)
      (Register.BTypeCompatible.set b r₂) =
      Register.BTypeCompatible.set b (userContentOf r₁ r₂) := by
    unfold userContentOf
    simp only [Register.BTypeCompatible, Register.TPIDR_EL0, Register.TPIDR2_EL0, Register.SPSR_EL1,
      Register.SPSR_EL2, Regs.ref_BitVec_64_get, Regs.ref_BitVec_64_set]
  rw [hcomm, ← h]

private theorem userContentRegsEq_set_step {r₁ r₂ : Regs} (h : UserContentRegsEq r₁ r₂)
    (b : Bool) :
    UserContentRegsEq (Register.__InstructionStep.set b r₁)
      (Register.__InstructionStep.set b r₂) := by
  unfold UserContentRegsEq at h ⊢
  have hcomm : userContentOf (Register.__InstructionStep.set b r₁)
      (Register.__InstructionStep.set b r₂) =
      Register.__InstructionStep.set b (userContentOf r₁ r₂) := by
    unfold userContentOf
    simp only [Register.__InstructionStep, Register.TPIDR_EL0, Register.TPIDR2_EL0,
      Register.SPSR_EL1,
      Register.SPSR_EL2, Regs.ref_Bool_set, Regs.ref_BitVec_64_get, Regs.ref_BitVec_64_set]
  rw [hcomm, ← h]

private theorem checkedDebugTargetFrom (ss : SecurityState) : Checked (DebugTargetFrom ss) := by
  unfold DebugTargetFrom
  refine checkedBind (checkedBind (pairedOccLabel 650) fun l => checkedUnknownBool l) fun _ => ?_
  refine checkedBind ?_ fun w7 => ?_
  · refine checkedBind (C6WalkQueryLeaf.ArmFull.Functions.HaveEL EL2) fun b => ?_
    split
    · split
      · exact pairedPure _
      · refine checkedBind (C6WalkQueryLeaf.ArmFull.Functions.HaveSecureEL2Ext ()) fun b2 => ?_
        split
        · refine checkedBind (C6WalkQueryLeaf.ArmFull.Functions.HaveEL EL3) fun b3 => ?_
          refine checkedBind (pairedPure _) fun b4 => ?_
          split
          · exact pairedPure _
          · exact checkedBind (checkedRegRead Register.SCR_EL3
              (fun h => (congrArg Register.SCR_EL3.get h).symm)) fun _ => pairedPure _
        · exact pairedPure _
    · exact pairedPure _
  · refine checkedBind ?_ fun r2 => ?_
    · split
      · refine checkedBind (C6WalkQueryLeaf.ArmFull.Functions.ELUsingAArch32 EL2) fun b => ?_
        split
        · refine checkedBind (by
              unfold HDCR_read
              exact checkedBind (checkedRegRead Register._HDCR
                (fun h => (congrArg Register._HDCR.get h).symm)) fun _ =>
                checkedBind (checkedRegRead Register.MDCR_EL2
                  (fun h => (congrArg Register.MDCR_EL2.get h).symm)) fun _ => pairedPure _)
            fun _ => ?_
          refine checkedBind (pairedPure _) fun b2 => ?_
          split
          · exact pairedPure _
          · refine checkedBind (by
                unfold HCR_read
                exact checkedBind (checkedRegRead Register._HCR
                  (fun h => (congrArg Register._HCR.get h).symm)) fun _ =>
                  checkedBind (checkedRegRead Register.HCR_EL2
                    (fun h => (congrArg Register.HCR_EL2.get h).symm)) fun _ => pairedPure _)
              fun _ => pairedPure _
        · refine checkedBind (checkedRegRead Register.MDCR_EL2
              (fun h => (congrArg Register.MDCR_EL2.get h).symm)) fun _ => ?_
          refine checkedBind (pairedPure _) fun b2 => ?_
          split
          · exact pairedPure _
          · exact checkedBind (checkedRegRead Register.HCR_EL2
              (fun h => (congrArg Register.HCR_EL2.get h).symm)) fun _ => pairedPure _
      · exact pairedPure _
    · refine checkedBind (checkedBind (pairedOccLabel 651) fun l => checkedUnknownVector l 2)
        fun _ => ?_
      split
      · exact pairedPure _
      · refine checkedBind ?_ fun _ => pairedPure _
        refine checkedBind (C6WalkQueryLeaf.ArmFull.Functions.HaveEL EL3) fun b => ?_
        split
        · refine checkedBind (checkedBind (C6WalkQueryLeaf.ArmFull.Functions.HaveAArch64 ())
            fun _ => pairedPure _) fun _ => pairedPure _
        · exact checkedBind (pairedPure _) fun _ => pairedPure _

private theorem haveEL_regs (el : BitVec 2) {s t : State} {b : Bool}
    (h : HaveEL el s = .ok b t) : t.regs = s.regs := by
  unfold HaveEL at h
  split at h
  · cases h; rfl
  · split at h
    · obtain ⟨_, _, r1, r2⟩ := bind_success _ _ h
      rw [feature_run] at r1; cases r1
      split at r2
      · cases r2; rfl
      · rw [feature_run] at r2; cases r2; rfl
    · obtain ⟨_, _, r1, r2⟩ := bind_success _ _ h
      rw [feature_run] at r1; cases r1
      split at r2
      · cases r2; rfl
      · rw [feature_run] at r2; cases r2; rfl

private theorem debugTargetFrom_regs (ss : SecurityState) {s t : State} {el : BitVec 2}
    (h : DebugTargetFrom ss s = .ok el t) : t.regs = s.regs := by
  unfold DebugTargetFrom at h
  obtain ⟨_, s1, r1, h⟩ := bind_success _ _ h
  have hr1 : s1.regs = s.regs := by
    obtain ⟨_, _, ra, rb⟩ := bind_success _ _ r1
    cases ra; cases rb; rfl
  obtain ⟨w7, s2, r2, h⟩ := bind_success _ _ h
  have hr2 : s2.regs = s1.regs := by
    obtain ⟨b, s2a, r2a, r2b⟩ := bind_success _ _ r2
    have h2a := haveEL_regs EL2 r2a
    split at r2b
    · split at r2b
      · cases r2b; exact h2a
      · obtain ⟨b2, s2b, r2c, r2d⟩ := bind_success _ _ r2b
        have h2c : s2b.regs = s2a.regs := by
          unfold HaveSecureEL2Ext at r2c; rw [feature_run] at r2c; cases r2c; rfl
        split at r2d
        · obtain ⟨b3, s2c, r2e, r2f⟩ := bind_success _ _ r2d
          have h2e := haveEL_regs EL3 r2e
          obtain ⟨_, _, r2g, r2h⟩ := bind_success _ _ r2f
          cases r2g
          split at r2h
          · cases r2h; exact h2e.trans (h2c.trans h2a)
          · obtain ⟨_, _, r2i, r2j⟩ := bind_success _ _ r2h
            cases r2i; cases r2j; exact h2e.trans (h2c.trans h2a)
        · cases r2d; exact h2c.trans h2a
    · cases r2b; exact h2a
  obtain ⟨r2v, s3, r3, h⟩ := bind_success _ _ h
  have hr3 : s3.regs = s2.regs := by
    split at r3
    · obtain ⟨b, s3a, r3a, r3b⟩ := bind_success _ _ r3
      have h3a : s3a.regs = s2.regs := by
        have := IsaWitness.Std.Exception.Iesb.elUsingAArch32_regs EL2 s2
        rw [r3a] at this; exact this
      split at r3b
      · obtain ⟨_, s3b, r3c, r3d⟩ := bind_success _ _ r3b
        have h3c : s3b.regs = s3a.regs := by
          unfold HDCR_read at r3c
          obtain ⟨_, _, x1, x2⟩ := bind_success _ _ r3c
          cases x1; obtain ⟨_, _, x3, x4⟩ := bind_success _ _ x2; cases x3; cases x4; rfl
        obtain ⟨_, _, r3e, r3f⟩ := bind_success _ _ r3d
        cases r3e
        split at r3f
        · cases r3f; exact h3c.trans h3a
        · obtain ⟨_, s3c, r3g, r3h⟩ := bind_success _ _ r3f
          have h3g : s3c.regs = s3b.regs := by
            unfold HCR_read at r3g
            obtain ⟨_, _, x1, x2⟩ := bind_success _ _ r3g
            cases x1; obtain ⟨_, _, x3, x4⟩ := bind_success _ _ x2; cases x3; cases x4; rfl
          cases r3h; exact h3g.trans (h3c.trans h3a)
      · obtain ⟨_, _, r3c, r3d⟩ := bind_success _ _ r3b
        cases r3c
        obtain ⟨_, _, r3e, r3f⟩ := bind_success _ _ r3d
        cases r3e
        split at r3f
        · cases r3f; exact h3a
        · obtain ⟨_, _, r3g, r3h⟩ := bind_success _ _ r3f
          cases r3g; cases r3h; exact h3a
    · cases r3; rfl
  obtain ⟨_, s4, r4, h⟩ := bind_success _ _ h
  have hr4 : s4.regs = s3.regs := by
    obtain ⟨_, _, ra, rb⟩ := bind_success _ _ r4
    cases ra; cases rb; rfl
  have hr5 : t.regs = s4.regs := by
    split at h
    · cases h; rfl
    · obtain ⟨_, s5, r5, r6⟩ := bind_success _ _ h
      cases r6
      obtain ⟨b, s5a, r5a, r5b⟩ := bind_success _ _ r5
      have h5a := haveEL_regs EL3 r5a
      split at r5b
      · obtain ⟨_, s5b, r5c, r5d⟩ := bind_success _ _ r5b
        obtain ⟨_, s5c, r5e, r5f⟩ := bind_success _ _ r5c
        have h5e : s5c.regs = s5a.regs := by
          unfold HaveAArch64 at r5e
          obtain ⟨_, _, x0, x1⟩ := bind_success _ _ r5e
          rw [feature_run] at x0; cases x0
          by_cases hf0 : featureAt s5a.regs .FEAT_AA64EL0 = true
          · simp only [hf0, ↓reduceIte, pure_bind] at x1; cases x1; rfl
          · simp only [Bool.not_eq_true] at hf0
            simp only [hf0, Bool.false_eq_true, ↓reduceIte] at x1
            obtain ⟨_, _, x2, x3⟩ := bind_success _ _ x1
            rw [feature_run] at x2; cases x2
            by_cases hf1 : featureAt s5a.regs .FEAT_AA64EL1 = true
            · simp only [hf1, ↓reduceIte, pure_bind] at x3; cases x3; rfl
            · simp only [Bool.not_eq_true] at hf1
              simp only [hf1, Bool.false_eq_true, ↓reduceIte] at x3
              obtain ⟨_, _, x4, x5⟩ := bind_success _ _ x3
              rw [feature_run] at x4; cases x4
              by_cases hf2 : featureAt s5a.regs .FEAT_AA64EL2 = true
              · simp only [hf2, ↓reduceIte] at x5; cases x5; rfl
              · simp only [Bool.not_eq_true] at hf2
                simp only [hf2, Bool.false_eq_true, ↓reduceIte] at x5
                rw [feature_run] at x5; cases x5; rfl
        cases r5f; cases r5d; exact h5e.trans h5a
      · obtain ⟨_, _, r5c, r5d⟩ := bind_success _ _ r5b
        cases r5c; cases r5d; exact h5a
  exact hr5.trans (hr4.trans (hr3.trans (hr2.trans hr1)))

private theorem checkSoftwareStep_off_occ {s₁ s₂ u₁ u₂ : State}
    (hp : WalkPair s₁ s₂)
    (hss₁ : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s₁.regs) = 0#1)
    (hr₁ : CheckSoftwareStep () s₁ = .ok () u₁)
    (hr₂ : CheckSoftwareStep () s₂ = .ok () u₂)
    (hev₁ : u₁.events = s₁.events) (hev₂ : u₂.events = s₂.events) :
    u₁.choiceOcc = u₂.choiceOcc := by
  have hjp : ∀ b : Bool, Checked (if b = true then do
      let w__4 ← readReg Register.MDSCR_EL1
      pure (_get_MDSCR_EL1_Type_SS w__4 == 1#1)
    else pure false : SailM Bool) := fun b => by
    split
    · exact checkedBind (checkedRegRead Register.MDSCR_EL1
        (fun h => (congrArg Register.MDSCR_EL1.get h).symm)) fun _ => pairedPure _
    · exact pairedPure false
  have hcond : Checked (do
      let w__0 ← DebugTarget ()
      let w__1 ← ELUsingAArch32 w__0
      have __do_jp : Bool → SailM Bool := fun __do_lift =>
        if __do_lift = true then do
          let w__4 ← readReg Register.MDSCR_EL1
          pure (_get_MDSCR_EL1_Type_SS w__4 == 1#1)
        else pure false
      if (!w__1) = true then do
        let __do_lift ← AArch64_GenerateDebugExceptions ()
        __do_jp __do_lift
      else do
        let __do_lift ← pure false
        __do_jp __do_lift : SailM Bool) := by
    refine checkedBind (by
      unfold DebugTarget
      exact checkedBind (C6WalkQueryLeaf.ArmFull.Functions.CurrentSecurityState ())
        checkedDebugTargetFrom) fun el => ?_
    refine checkedBind (C6WalkQueryLeaf.ArmFull.Functions.ELUsingAArch32 el) fun is32 => ?_
    split
    · exact checkedBind (C6WalkQueryLeaf.ArmFull.Functions.AArch64_GenerateDebugExceptions ()) hjp
    · exact checkedBind (pairedPure false) hjp
  unfold CheckSoftwareStep at hr₁ hr₂
  obtain ⟨b₁, v₁, rv₁, rest₁⟩ := bind_success _ _ hr₁
  obtain ⟨b₂, v₂, rv₂, rest₂⟩ := bind_success _ _ hr₂
  have hb₁ : b₁ = false := by
    obtain ⟨el, s1, r1, rv1⟩ := bind_success _ _ rv₁
    have h1 : s1.regs = s₁.regs := by
      unfold DebugTarget at r1
      obtain ⟨ss, s0, r0a, r0b⟩ := bind_success _ _ r1
      have h0 := IsaWitness.Std.Exception.Iesb.currentSecurity_regs s₁
      rw [r0a] at h0
      exact (debugTargetFrom_regs ss r0b).trans h0
    obtain ⟨is32, s2, r2, rv1⟩ := bind_success _ _ rv1
    have h2 : s2.regs = s1.regs := by
      have := IsaWitness.Std.Exception.Iesb.elUsingAArch32_regs el s1
      rw [r2] at this; exact this
    simp only [pure_bind] at rv1
    split at rv1
    · obtain ⟨gen, s4, r4, rv1⟩ := bind_success _ _ rv1
      have h4 : Register.MDSCR_EL1.get s4.regs = Register.MDSCR_EL1.get s2.regs := by
        have hw := S1WF.ArmFull.Functions.AArch64_GenerateDebugExceptions () s2
        rw [r4] at hw
        unfold Decode.CacheWalk.walkSnapshot at hw
        have hg := congrArg Register.MDSCR_EL1.get hw
        simpa [Decode.CacheWalk.walkWrites, Footprint.restore, Loc.copy, Register.MDSCR_EL1,
          IsaWitness.Std.Kit.Core.ObservationFrame.stateOf] using hg
      split at rv1
      · obtain ⟨md, s5, r5, r6⟩ := bind_success _ _ rv1
        cases r5; cases r6
        rw [h4, h2, h1, hss₁]; rfl
      · cases rv1; rfl
    · simp only [Bool.false_eq_true, ↓reduceIte] at rv1
      cases rv1; rfl
  subst hb₁
  obtain ⟨e₁, he₁⟩ := hcond.1 rv₁
  obtain ⟨e₂, he₂⟩ := hcond.1 rv₂
  have hv₁_ev : v₁.events = u₁.events := by
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, pure_bind] at rest₁
    obtain ⟨_, _, rw1, rp1⟩ := bind_success _ _ rest₁
    cases rw1; cases rp1; rfl
  have he1_nil : e₁ = [] := by
    have := eventDelta_of_appends he₁
    unfold eventDelta at this
    rw [hv₁_ev, hev₁] at this
    simpa using this.symm
  obtain ⟨hbEq, _, hwa⟩ := hcond.2 hp rv₁ rv₂ he₁ he₂ (fun _ h => by simp [he1_nil] at h)
  subst hbEq
  have hv₁_occ : u₁.choiceOcc = v₁.choiceOcc := by
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, pure_bind] at rest₁
    obtain ⟨_, _, rw1, rp1⟩ := bind_success _ _ rest₁
    cases rw1; cases rp1; rfl
  have hv₂_occ : u₂.choiceOcc = v₂.choiceOcc := by
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, pure_bind] at rest₂
    obtain ⟨_, _, rw2, rp2⟩ := bind_success _ _ rest₂
    cases rw2; cases rp2; rfl
  rw [hv₁_occ, hv₂_occ]
  exact hwa.pair.occurrences

/-! ## Weak (`WalkRegsEq`) congruence helpers for `CreateAccDescIFetch` & `CheckSoftwareStep` -/

private theorem pair_of_walkCongr_checked {P : State → Prop} {α : Type} {m : SailM α}
    (hw : WalkCongr.WalkCongrOn P m) (hc : Checked m)
    {s₁ s₂ t₁ t₂ : State} {v₁ v₂ : α}
    (hp : P s₁) (hwregs : WalkCongr.WalkRegsEq s₁.regs s₂.regs)
    (hcs : s₁.choiceState = s₂.choiceState) (hocc : s₁.choiceOcc = s₂.choiceOcc)
    (hr₁ : m s₁ = .ok v₁ t₁) (hr₂ : m s₂ = .ok v₂ t₂)
    (hev₁ : t₁.events = s₁.events) :
    v₁ = v₂ ∧ t₁.choiceOcc = t₂.choiceOcc := by
  let sMid : State := { s₁ with regs := s₂.regs }
  have hsame : WalkCongr.SamePub (fun _ => True) s₁ sMid :=
    WalkCongr.samePub_of_sameNonReg ⟨hwregs, rfl⟩
  obtain ⟨tMid, hrMid, htSame⟩ := hw.run (fun _ => True) s₁ sMid t₁ v₁ hp hsame hr₁
    (fun _ _ => trivial)
  have hevMid : tMid.events = sMid.events := htSame.events.symm.trans hev₁
  obtain ⟨e₂, he₂⟩ := hc.1 hr₂
  have hwp : WalkPair sMid s₂ := ⟨userContentRegsEq_refl s₂.regs, hcs, hocc⟩
  have hpair := hc.2 hwp hrMid hr₂ (noEventsAppends hevMid) he₂ (fun _ h => by simp at h)
  exact ⟨hpair.1, htSame.choiceOcc.trans hpair.2.2.pair.occurrences⟩

private theorem congrGenMpamIfetch_local (el : BitVec 2) :
    WalkCongr.WalkCongr (_root_.ArmFull.Functions.GenMPAMatEL .AccessType_IFETCH el) := by
  unfold _root_.ArmFull.Functions.GenMPAMatEL
  refine WalkCongr.congrRunE (WalkCongr.congrBindE ?_ (fun _ => ?_))
  · exact WalkCongr.congrBindE (WalkCongr.congrLiftE (WalkCongr.congrOccLabel 768))
      (fun label => WalkCongr.congrLiftE (WalkCongr.congrUnknownVector label 2))
  · refine WalkCongr.congrBindE
      (WalkCongr.congrLiftE (WalkCongrLeaf.ArmFull.Functions.SecurityStateAtEL el)) ?_
    intro security
    dsimp only
    walk_congr_step
    · change WalkCongr.WalkCongrE (do
        let p ← liftM (ArmFull.readReg Register.PSTATE)
        liftM (_root_.ArmFull.Functions.ELFromM32 p.M) : SailME MPAMinfo (Bool × BitVec 2))
      refine WalkCongr.congrPstateBindE (fun _ => rfl) fun p => ?_
      exact WalkCongr.congrLiftE (WalkCongrLeaf.ArmFull.Functions.ELFromM32 p.M)
    · exact WalkCongr.congrExceptCont _ _ (fun _ => WalkCongr.congrPureE _)
    · exact WalkCongr.congrPureE _
    · refine WalkCongr.congrExceptCont _ _ ?_
      intro pair
      walk_congr_step

private theorem congrCreateAccDescIFetch_local :
    WalkCongr.WalkCongr (CreateAccDescIFetch ()) :=
  congrNewDescriptorFromQueries .AccessType_IFETCH
    WalkCongrLeaf.ArmFull.Functions.SecurityStateAtEL
    (congrCurrentMPAM .AccessType_IFETCH congrGenMpamIfetch_local)

private theorem walkRegsEq_set_btype_local {r₁ r₂ : Regs}
    (h : WalkCongr.WalkRegsEq r₁ r₂) (b : Bool) :
    WalkCongr.WalkRegsEq
      (Register.BTypeCompatible.set b r₁) (Register.BTypeCompatible.set b r₂) :=
  ⟨h.pstate, h.feat, h.variant, h.tstate, h.b64, h.b128, h.b32, h.b2,
   h.bInt, h.bBool, h.bVecBool32, h.bOptIrq, h.bSignal⟩

private theorem walkRegsEq_set_step_local {r₁ r₂ : Regs}
    (h : WalkCongr.WalkRegsEq r₁ r₂) (b : Bool) :
    WalkCongr.WalkRegsEq
      (Register.__InstructionStep.set b r₁) (Register.__InstructionStep.set b r₂) := by
  refine ⟨h.pstate, h.feat, h.variant, h.tstate, h.b64, h.b128, h.b32, h.b2,
    h.bInt, ?_, h.bVecBool32, h.bOptIrq, h.bSignal⟩
  intro reg hreg
  have hne : reg ≠ .__InstructionStep := fun e => by subst e; cases hreg
  simpa only [Register.__InstructionStep, Regs.ref_Bool, RegMap.set, hne, ite_false] using
    h.bBool reg hreg

private theorem elUsingAArch32_el2_false {s t : State} {b : Bool}
    (h32 : featureAt s.regs .FEAT_AA32EL2 = false)
    (hr : ELUsingAArch32 EL2 s = .ok b t) : b = false := by
  have hrun := Regime.elUsing_run EL2 s Regime.el2_ne
  rw [hr] at hrun
  have hv : (Regime.elUsing EL2 s).1 = false := by
    simp only [Regime.elUsing, Regime.elK, Regime.bump_regs, Regime.isSecureBelowEL3_regs]
    simp (config := { decide := true }) [Regime.haveAArch32EL, h32]
  have heq : b = (Regime.elUsing EL2 s).1 := by
    cases hrun; rfl
  exact heq.trans hv

private theorem congrBindOn_local {P Q : State → Prop} {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : WalkCongr.WalkCongrOn P m)
    (hkeep : ∀ s t a, P s → m s = .ok a t → Q t)
    (hk : ∀ a, WalkCongr.WalkCongrOn Q (k a)) :
    WalkCongr.WalkCongrOn P (m >>= k) := by
  refine ⟨fun s1 t1 b hp hr => ?_, fun pub s1 s2 t1 b hp hs hr hreads => ?_⟩
  · obtain ⟨a, u1, h1, h2⟩ := bind_success m k hr
    obtain ⟨es1, he1⟩ := hm.appends s1 u1 a hp h1
    obtain ⟨es2, he2⟩ := (hk a).appends u1 t1 b (hkeep s1 u1 a hp h1) h2
    exact ⟨es1 ++ es2, by rw [he2, he1, List.append_assoc]⟩
  · obtain ⟨a, u1, h1, h2⟩ := bind_success m k hr
    obtain ⟨es1, he1⟩ := hm.appends s1 u1 a hp h1
    obtain ⟨es2, he2⟩ := (hk a).appends u1 t1 b (hkeep s1 u1 a hp h1) h2
    have hsp := WalkCongr.eventDelta_split he1 he2
    have hr1 : ∀ pa ∈ (eventDelta s1 u1).flatMap readBytes, pub pa := fun pa hpa =>
      hreads pa (by rw [hsp, List.flatMap_append]; exact List.mem_append_left _ hpa)
    have hr2 : ∀ pa ∈ (eventDelta u1 t1).flatMap readBytes, pub pa := fun pa hpa =>
      hreads pa (by rw [hsp, List.flatMap_append]; exact List.mem_append_right _ hpa)
    obtain ⟨u2, hu2, hsu⟩ := hm.run pub s1 s2 u1 a hp hs h1 hr1
    obtain ⟨t2, ht2, hst⟩ := (hk a).run pub u1 u2 t1 b (hkeep s1 u1 a hp h1) hsu h2 hr2
    exact ⟨t2, by simp only [Bind.bind, EStateM.bind, hu2, ht2], hst⟩

private theorem congrDebugTargetFrom (ss : SecurityState) :
    WalkCongr.WalkCongrOn (fun s => featureAt s.regs .FEAT_AA32EL2 = false)
      (DebugTargetFrom ss) := by
  unfold DebugTargetFrom
  refine congrBindOn_local (Q := fun s => featureAt s.regs .FEAT_AA32EL2 = false)
    (WalkCongr.congrToScoped (WalkCongr.congrBind (WalkCongr.congrOccLabel 650)
      fun l => WalkCongr.congrUnknownBool l))
    (fun s t _ hp hr => by
      obtain ⟨_, _, ra, rb⟩ := bind_success _ _ hr; cases ra; cases rb; exact hp) fun _ => ?_
  refine congrBindOn_local (Q := fun s => featureAt s.regs .FEAT_AA32EL2 = false)
    (WalkCongr.congrToScoped ?_) (fun s t _ hp r2 => ?_) fun w7 => ?_
  · refine WalkCongr.congrBind (WalkCongrLeaf.ArmFull.Functions.HaveEL EL2) fun b => ?_
    split
    · split
      · exact WalkCongr.congrPure _
      · refine WalkCongr.congrBind
          (WalkCongrLeaf.ArmFull.Functions.HaveSecureEL2Ext ()) fun b2 => ?_
        split
        · refine WalkCongr.congrBind
            (WalkCongrLeaf.ArmFull.Functions.HaveEL EL3) fun b3 => ?_
          refine WalkCongr.congrBind (WalkCongr.congrPure _) fun b4 => ?_
          split
          · exact WalkCongr.congrPure _
          · exact WalkCongr.congrBind (WalkCongr.congrBank64 .SCR_EL3 (by decide))
              fun _ => WalkCongr.congrPure _
        · exact WalkCongr.congrPure _
    · exact WalkCongr.congrPure _
  · obtain ⟨b, s2a, r2a, r2b⟩ := bind_success _ _ r2
    have h2a := haveEL_regs EL2 r2a
    have hr2 : t.regs = s.regs := by
      split at r2b
      · split at r2b
        · cases r2b; exact h2a
        · obtain ⟨b2, s2b, r2c, r2d⟩ := bind_success _ _ r2b
          have h2c : s2b.regs = s2a.regs := by
            unfold HaveSecureEL2Ext at r2c; rw [feature_run] at r2c; cases r2c; rfl
          split at r2d
          · obtain ⟨b3, s2c, r2e, r2f⟩ := bind_success _ _ r2d
            have h2e := haveEL_regs EL3 r2e
            obtain ⟨b4, s2d, r2g, r2h⟩ := bind_success _ _ r2f
            cases r2g
            split at r2h
            · cases r2h; exact h2e.trans (h2c.trans h2a)
            · obtain ⟨_, _, r2i, r2j⟩ := bind_success _ _ r2h
              cases r2i; cases r2j; exact h2e.trans (h2c.trans h2a)
          · cases r2d; exact h2c.trans h2a
      · cases r2b; exact h2a
    rw [hr2]; exact hp
  · refine congrBindOn_local (Q := fun _ => True) ?_ (fun _ _ _ _ _ => trivial) fun r2 => ?_
    · split
      · refine ⟨fun s1 t1 r hp hr => ?_, fun pub s1 s2 t1 r hp hs hr hreads => ?_⟩
        · obtain ⟨b, u1, hu1, hrest⟩ := bind_success _ _ hr
          have hb : b = false := elUsingAArch32_el2_false hp hu1
          subst hb
          obtain ⟨es1, he1⟩ :=
            (WalkCongrLeaf.ArmFull.Functions.ELUsingAArch32 EL2).appends s1 u1 false
              trivial hu1
          have hbr : WalkCongr.WalkCongr (do
              let mdcr ← readReg Register.MDCR_EL2
              let b2 ← pure (_get_MDCR_EL2_Type_TDE mdcr == 1#1)
              if b2 = true then pure true
              else do
                let hcr ← readReg Register.HCR_EL2
                pure (_get_HCR_EL2_Type_TGE hcr == 1#1) : SailM Bool) :=
            WalkCongr.congrBind (WalkCongr.congrBank64 .MDCR_EL2 (by decide)) fun _ =>
              WalkCongr.congrBind (WalkCongr.congrPure _) fun _ => by
                split
                · exact WalkCongr.congrPure _
                · exact WalkCongr.congrBind (WalkCongr.congrBank64 .HCR_EL2 (by decide))
                    fun _ => WalkCongr.congrPure _
          simp only [Bool.false_eq_true, ↓reduceIte] at hrest
          obtain ⟨es2, he2⟩ := hbr.appends u1 t1 r trivial hrest
          exact ⟨es1 ++ es2, by rw [he2, he1, List.append_assoc]⟩
        · obtain ⟨b, u1, hu1, hrest⟩ := bind_success _ _ hr
          have hb : b = false := elUsingAArch32_el2_false hp hu1
          subst hb
          obtain ⟨es1, he1⟩ :=
            (WalkCongrLeaf.ArmFull.Functions.ELUsingAArch32 EL2).appends s1 u1 false
              trivial hu1
          have hbr : WalkCongr.WalkCongr (do
              let mdcr ← readReg Register.MDCR_EL2
              let b2 ← pure (_get_MDCR_EL2_Type_TDE mdcr == 1#1)
              if b2 = true then pure true
              else do
                let hcr ← readReg Register.HCR_EL2
                pure (_get_HCR_EL2_Type_TGE hcr == 1#1) : SailM Bool) :=
            WalkCongr.congrBind (WalkCongr.congrBank64 .MDCR_EL2 (by decide)) fun _ =>
              WalkCongr.congrBind (WalkCongr.congrPure _) fun _ => by
                split
                · exact WalkCongr.congrPure _
                · exact WalkCongr.congrBind (WalkCongr.congrBank64 .HCR_EL2 (by decide))
                    fun _ => WalkCongr.congrPure _
          simp only [Bool.false_eq_true, ↓reduceIte] at hrest
          obtain ⟨es2, he2⟩ := hbr.appends u1 t1 r trivial hrest
          have hsp := WalkCongr.eventDelta_split he1 he2
          have hr1 : ∀ pa ∈ (eventDelta s1 u1).flatMap readBytes, pub pa := fun pa hpa =>
            hreads pa (by rw [hsp, List.flatMap_append]; exact List.mem_append_left _ hpa)
          have hr2 : ∀ pa ∈ (eventDelta u1 t1).flatMap readBytes, pub pa := fun pa hpa =>
            hreads pa (by rw [hsp, List.flatMap_append]; exact List.mem_append_right _ hpa)
          obtain ⟨u2, hu2, hsu⟩ :=
            (WalkCongrLeaf.ArmFull.Functions.ELUsingAArch32 EL2).run pub s1 s2 u1 false
              trivial hs hu1 hr1
          obtain ⟨t2, ht2, hst⟩ := hbr.run pub u1 u2 t1 r trivial hsu hrest hr2
          exact ⟨t2, by rw [bind_okS hu2]; simpa only [Bool.false_eq_true, ↓reduceIte] using ht2,
            hst⟩
      · exact WalkCongr.congrToScoped (WalkCongr.congrPure _)
    · refine WalkCongr.congrToScoped (WalkCongr.congrBind
        (WalkCongr.congrBind (WalkCongr.congrOccLabel 651)
          fun l => WalkCongr.congrUnknownVector l 2) fun _ => ?_)
      split
      · exact WalkCongr.congrPure _
      · refine WalkCongr.congrBind ?_ fun _ => WalkCongr.congrPure _
        refine WalkCongr.congrBind (WalkCongrLeaf.ArmFull.Functions.HaveEL EL3) fun b => ?_
        split
        · refine WalkCongr.congrBind (WalkCongr.congrBind
            (WalkCongrLeaf.ArmFull.Functions.HaveAArch64 ())
            fun _ => WalkCongr.congrPure _) fun _ => WalkCongr.congrPure _
        · exact WalkCongr.congrBind (WalkCongr.congrPure _) fun _ => WalkCongr.congrPure _

private theorem checkSoftwareStep_off_occ_weak {s₁ s₂ u₁ u₂ : State}
    (hwregs : WalkCongr.WalkRegsEq s₁.regs s₂.regs)
    (hcs : s₁.choiceState = s₂.choiceState) (hocc : s₁.choiceOcc = s₂.choiceOcc)
    (h32₁ : featureAt s₁.regs .FEAT_AA32EL2 = false)
    (hss₁ : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s₁.regs) = 0#1)
    (hr₁ : CheckSoftwareStep () s₁ = .ok () u₁)
    (hr₂ : CheckSoftwareStep () s₂ = .ok () u₂)
    (hev₁ : u₁.events = s₁.events) (hev₂ : u₂.events = s₂.events) :
    u₁.choiceOcc = u₂.choiceOcc := by
  have hjpC : ∀ b : Bool, Checked (if b = true then do
      let w__4 ← readReg Register.MDSCR_EL1
      pure (_get_MDSCR_EL1_Type_SS w__4 == 1#1)
    else pure false : SailM Bool) := fun b => by
    split
    · exact checkedBind (checkedRegRead Register.MDSCR_EL1
        (fun h => (congrArg Register.MDSCR_EL1.get h).symm)) fun _ => pairedPure _
    · exact pairedPure false
  have hcondC : Checked (do
      let w__0 ← DebugTarget ()
      let w__1 ← ELUsingAArch32 w__0
      have __do_jp : Bool → SailM Bool := fun __do_lift =>
        if __do_lift = true then do
          let w__4 ← readReg Register.MDSCR_EL1
          pure (_get_MDSCR_EL1_Type_SS w__4 == 1#1)
        else pure false
      if (!w__1) = true then do
        let __do_lift ← AArch64_GenerateDebugExceptions ()
        __do_jp __do_lift
      else do
        let __do_lift ← pure false
        __do_jp __do_lift : SailM Bool) := by
    refine checkedBind (by
      unfold DebugTarget
      exact checkedBind (C6WalkQueryLeaf.ArmFull.Functions.CurrentSecurityState ())
        checkedDebugTargetFrom) fun el => ?_
    refine checkedBind (C6WalkQueryLeaf.ArmFull.Functions.ELUsingAArch32 el) fun is32 => ?_
    split
    · exact checkedBind (C6WalkQueryLeaf.ArmFull.Functions.AArch64_GenerateDebugExceptions ()) hjpC
    · exact checkedBind (pairedPure false) hjpC
  have hjpW : ∀ b : Bool, WalkCongr.WalkCongr (if b = true then do
      let w__4 ← readReg Register.MDSCR_EL1
      pure (_get_MDSCR_EL1_Type_SS w__4 == 1#1)
    else pure false : SailM Bool) := fun b => by
    split
    · exact WalkCongr.congrBind (WalkCongr.congrBank64 .MDSCR_EL1 (by decide))
        fun _ => WalkCongr.congrPure _
    · exact WalkCongr.congrPure false
  have hcondW : WalkCongr.WalkCongrOn (fun s => featureAt s.regs .FEAT_AA32EL2 = false) (do
      let w__0 ← DebugTarget ()
      let w__1 ← ELUsingAArch32 w__0
      have __do_jp : Bool → SailM Bool := fun __do_lift =>
        if __do_lift = true then do
          let w__4 ← readReg Register.MDSCR_EL1
          pure (_get_MDSCR_EL1_Type_SS w__4 == 1#1)
        else pure false
      if (!w__1) = true then do
        let __do_lift ← AArch64_GenerateDebugExceptions ()
        __do_jp __do_lift
      else do
        let __do_lift ← pure false
        __do_jp __do_lift : SailM Bool) := by
    refine congrBindOn_local (Q := fun _ => True) (by
      unfold DebugTarget
      exact congrBindOn_local (Q := fun s => featureAt s.regs .FEAT_AA32EL2 = false)
        (WalkCongr.congrToScoped (WalkCongrLeaf.ArmFull.Functions.CurrentSecurityState ()))
        (fun s t _ hp hr => by
          have h0 := IsaWitness.Std.Exception.Iesb.currentSecurity_regs s
          rw [hr] at h0; change t.regs = s.regs at h0; rw [h0]; exact hp)
        congrDebugTargetFrom)
      (fun _ _ _ _ _ => trivial) fun el => ?_
    refine WalkCongr.congrToScoped (WalkCongr.congrBind
      (WalkCongrLeaf.ArmFull.Functions.ELUsingAArch32 el) fun is32 => ?_)
    split
    · exact WalkCongr.congrBind
        (WalkCongrLeaf.ArmFull.Functions.AArch64_GenerateDebugExceptions ()) hjpW
    · exact WalkCongr.congrBind (WalkCongr.congrPure false) hjpW
  unfold CheckSoftwareStep at hr₁ hr₂
  obtain ⟨b₁, v₁, rv₁, rest₁⟩ := bind_success _ _ hr₁
  obtain ⟨b₂, v₂, rv₂, rest₂⟩ := bind_success _ _ hr₂
  have hb₁ : b₁ = false := by
    obtain ⟨el, s1, r1, rv1⟩ := bind_success _ _ rv₁
    have h1 : s1.regs = s₁.regs := by
      unfold DebugTarget at r1
      obtain ⟨ss, s0, r0a, r0b⟩ := bind_success _ _ r1
      have h0 := IsaWitness.Std.Exception.Iesb.currentSecurity_regs s₁
      rw [r0a] at h0
      exact (debugTargetFrom_regs ss r0b).trans h0
    obtain ⟨is32, s2, r2, rv1⟩ := bind_success _ _ rv1
    have h2 : s2.regs = s1.regs := by
      have := IsaWitness.Std.Exception.Iesb.elUsingAArch32_regs el s1
      rw [r2] at this; exact this
    simp only [pure_bind] at rv1
    split at rv1
    · obtain ⟨gen, s4, r4, rv1⟩ := bind_success _ _ rv1
      have h4 : Register.MDSCR_EL1.get s4.regs = Register.MDSCR_EL1.get s2.regs := by
        have hw := S1WF.ArmFull.Functions.AArch64_GenerateDebugExceptions () s2
        rw [r4] at hw
        unfold Decode.CacheWalk.walkSnapshot at hw
        have hg := congrArg Register.MDSCR_EL1.get hw
        simpa [Decode.CacheWalk.walkWrites, Footprint.restore, Loc.copy, Register.MDSCR_EL1,
          IsaWitness.Std.Kit.Core.ObservationFrame.stateOf] using hg
      split at rv1
      · obtain ⟨md, s5, r5, r6⟩ := bind_success _ _ rv1
        cases r5; cases r6
        rw [h4, h2, h1, hss₁]; rfl
      · cases rv1; rfl
    · simp only [Bool.false_eq_true, ↓reduceIte] at rv1
      cases rv1; rfl
  subst hb₁
  have hv₁_ev : v₁.events = s₁.events := by
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, pure_bind] at rest₁
    obtain ⟨_, _, rw1, rp1⟩ := bind_success _ _ rest₁
    cases rw1; cases rp1; exact hev₁
  obtain ⟨hbEq, hvOcc⟩ :=
    pair_of_walkCongr_checked hcondW hcondC h32₁ hwregs hcs hocc rv₁ rv₂ hv₁_ev
  subst hbEq
  have hv₁_occ : u₁.choiceOcc = v₁.choiceOcc := by
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, pure_bind] at rest₁
    obtain ⟨_, _, rw1, rp1⟩ := bind_success _ _ rest₁
    cases rw1; cases rp1; rfl
  have hv₂_occ : u₂.choiceOcc = v₂.choiceOcc := by
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, pure_bind] at rest₂
    obtain ⟨_, _, rw2, rp2⟩ := bind_success _ _ rest₂
    cases rw2; cases rp2; rfl
  rw [hv₁_occ, hv₂_occ]
  exact hvOcc

/-! ## `AArch64_MemSingle_read` (IFETCH, aligned 4-byte) two-run pairing -/

theorem ifetchSingleRead_pair_weak
    {s₁ s₂ : State} {pc : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    {pubMem : Nat → Prop} {pa : Nat} {upd : Option LeafUpdate}
    (haligned : pc.toNat % 4 = 0)
    (hreg : runVal (TranslationRegime EL0) s₁ = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s₁.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s₁.regs) = 0#1)
    (htlb : Register.__tlb_enabled.get s₁.regs = false)
    (hrme : featureAt s₁.regs .FEAT_RME = false)
    (hwregs : WalkCongr.WalkRegsEq s₁.regs s₂.regs)
    (hcs : s₁.choiceState = s₂.choiceState)
    (hocc : s₁.choiceOcc = s₂.choiceOcc)
    (hmem : ∀ a, pubMem a → s₁.mem.get? a = s₂.mem.get? a)
    (htab : ∀ a ∈ (translate c (memOf s₁) fetchAccess pc).reads, ∀ i < 8, pubMem (a + i))
    (hifetch : acc.acctype = .AccessType_IFETCH)
    (haccess : accessOf acc true = fetchAccess)
    (htag : acc.tagchecked = false)
    (htx : acc.transactional = false)
    (I₁ : InScope s₁ pc acc c) (I₂ : InScope s₂ pc acc c)
    (hlse2₁ : featureAt s₁.regs .FEAT_LSE2 = true)
    (hlse2₂ : featureAt s₂.regs .FEAT_LSE2 = true)
    (hok : okResult (translate c (memOf s₁) fetchAccess pc) = some (pa, upd))
    (hcode : ∀ i < 4, isMMIO (pa + i) = false ∧ pubMem (pa + i) ∧
      ((applyUpdate c.ee s₁.mem upd).get? (pa + i)).isSome) :
    ∃ (w : BitVec 32) (t₁ t₂ : State) (es₁ es₂ : List Event),
      AArch64_MemSingle_read pc 4 acc true s₁ = .ok w t₁ ∧
      AArch64_MemSingle_read pc 4 acc true s₂ = .ok w t₂ ∧
      t₁.events.toList = s₁.events.toList ++ es₁ ∧
      t₂.events.toList = s₂.events.toList ++ es₂ ∧
      es₁.map eraseValue = es₂.map eraseValue ∧
      t₁.regs = (leafBase acc (translate c (memOf s₁) fetchAccess pc) s₁).regs ∧
      t₂.regs = (leafBase acc (translate c (memOf s₁) fetchAccess pc) s₂).regs ∧
      t₁.choiceState = s₁.choiceState ∧ t₂.choiceState = s₂.choiceState ∧
      t₁.choiceOcc = t₂.choiceOcc ∧
      t₁.mem = applyUpdate c.ee s₁.mem upd ∧
      t₂.mem = applyUpdate c.ee s₂.mem upd := by
  have qty : inQuantity16 pc 4 :=
    inQuantity16_of_aligned (Or.inr (Or.inr (Or.inl rfl))) (by
      unfold isAligned; simpa using haligned)
  -- Step 1: initial draw (occLabel 1631 + undefBvAt)
  obtain ⟨l₀, p₁, p₂, hl₁, hl₂, f₁, f₂, hpocc⟩ := occ_pair (site := 1631) hocc
  obtain ⟨initV, hv₁, hv₂⟩ := undefBvAt_pair l₀ (Sail.Int.toNatChecked ((4 : Int) * 8))
    (f₁.2.2.2.1.trans (hcs.trans f₂.2.2.2.1.symm))
  have J₁ := inScope_same_regs_mem I₁ f₁.1 f₁.2.1
  have J₂ := inScope_same_regs_mem I₂ f₂.1 f₂.2.1
  have hmem₁ : memOf p₁ = memOf s₁ := by unfold memOf; rw [f₁.2.1]
  have hmem₂ : memOf p₂ = memOf s₂ := by unfold memOf; rw [f₂.2.1]
  -- Step 2: AArch64_TranslateAddress on both states
  obtain ⟨ad₁, m₁, htr₁, alt₁, halt₁, evs₁, hag₁, walk₁, hacc₁⟩ :=
    translateAddress J₁ (Or.inr (Or.inl hifetch)) true (4 : Int)
  obtain ⟨ad₂, m₂, htr₂, alt₂, halt₂, evs₂, hag₂, walk₂, _⟩ :=
    translateAddress J₂ (Or.inr (Or.inl hifetch)) true (4 : Int)
  have htrMemEq : translate c (memOf s₂) fetchAccess pc =
      translate c (memOf s₁) fetchAccess pc := by
    refine readSetLocal c fetchAccess pc (memOf s₁) (memOf s₂) fun a ha i hi => ?_
    simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    rw [hmem (a + i) (htab a ha i hi)]
  -- Leaf base: leafBase only changes InGuardedPage (never mem, events, choiceState, choiceOcc)
  have hlb_mem : ∀ st R, (leafBase acc R st).mem = st.mem := by
    intro st R; unfold leafBase; cases R.leaf with
    | none => rfl
    | some q =>
      unfold regsAt igp; by_cases h : (acc.acctype == .AccessType_IFETCH) = true <;> simp [h]
  have hlb_ev : ∀ st R, (leafBase acc R st).events = st.events := by
    intro st R; unfold leafBase; cases R.leaf with
    | none => rfl
    | some q =>
      unfold regsAt igp; by_cases h : (acc.acctype == .AccessType_IFETCH) = true <;> simp [h]
  have hlb_cs : ∀ st R, (leafBase acc R st).choiceState = st.choiceState := by
    intro st R; unfold leafBase; cases R.leaf with
    | none => rfl
    | some q =>
      unfold regsAt igp; by_cases h : (acc.acctype == .AccessType_IFETCH) = true <;> simp [h]
  have hlb_regs_eq : ∀ st st' R, st.regs = st'.regs →
      (leafBase acc R st).regs = (leafBase acc R st').regs := by
    intro st st' R hr; unfold leafBase; cases R.leaf with
    | none => exact hr
    | some q =>
      unfold regsAt igp; by_cases h : (acc.acctype == .AccessType_IFETCH) = true <;> simp [h, hr]
  -- Walk reads agree on p₁ and p₂
  have hreadsAgree : ∀ a ∈ (eventDelta p₁ m₁).flatMap readBytes, memOf p₁ a = memOf p₂ a := by
    intro a ha
    have hev1 : m₁.events.toList = p₁.events.toList ++ evs₁ := by
      rw [walk₁.2.2.1, hlb_ev]
    rw [eventDelta_of_appends hev1] at ha
    obtain ⟨b, hb, i, hi, rfl⟩ := readBytes_mem_of_memAccesses hacc₁
      (fun x hx => translate_alt_update_addr_mem c (memOf p₁) (accessOf acc true) pc halt₁ hx) ha
    rw [hmem₁, haccess] at hb
    rw [hmem₁, hmem₂]
    simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    rw [hmem (b + i) (htab b hb i hi)]
  -- Pair the two translations via walkLeak_of_releaseControls_weak
  have hWL := WalkCongr.walkLeak_of_releaseControls_weak (fun s =>
      runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧
      _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1 ∧
      _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1)
    (fun _ h => h)
  obtain ⟨_, hFI₁⟩ := cfgAt_facts I₁.cfg
  obtain ⟨_, hFJ₁⟩ := cfgAt_facts J₁.cfg
  have hcreg : c.regime = .Regime_EL20 := by
    have h1 := hFI₁.regime; rw [hreg] at h1; exact Option.some.inj h1.symm
  have hrelp₁ : runVal (TranslationRegime EL0) p₁ = some .Regime_EL20 ∧
      _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get p₁.regs) = 0#1 ∧
      _get_EDSCR_Type_HDE (Register._EDSCR.get p₁.regs) = 0#1 :=
    ⟨hcreg ▸ hFJ₁.regime, f₁.1 ▸ hmde, f₁.1 ▸ hhde⟩
  obtain ⟨hadEq, hevEq, _, hmcs, hmocc, _⟩ :=
    hWL p₁ p₂ pc acc true (4 : Int) ad₁ ad₂ m₁ m₂ hrelp₁ (f₁.1 ▸ htlb) (f₁.1 ▸ hrme) I₁.el0
      (f₁.1.symm ▸ f₂.1.symm ▸ hwregs) (f₁.2.2.2.1.trans (hcs.trans f₂.2.2.2.1.symm)) hpocc
      htr₁ htr₂ hreadsAgree
  subst hadEq
  have hev1 : m₁.events.toList = p₁.events.toList ++ evs₁ := by rw [walk₁.2.2.1, hlb_ev]
  have hev2 : m₂.events.toList = p₂.events.toList ++ evs₂ := by rw [walk₂.2.2.1, hlb_ev]
  rw [eventDelta_of_appends hev1, eventDelta_of_appends hev2] at hevEq
  -- Identify alt₁ = alt₂ = ⟨.ok pa attrs nG gp, upd⟩ via okResult_singleton
  obtain ⟨attrs, nG, gp, hsing⟩ :=
    IsaWitness.Std.UserView.okResult_singleton (translate c (memOf s₁) fetchAccess pc) pa upd hok
  rw [hmem₁, haccess, hsing, List.mem_singleton] at halt₁
  rw [hmem₂, haccess, htrMemEq, hsing, List.mem_singleton] at halt₂
  subst halt₁
  rw [halt₂] at walk₂
  obtain ⟨_, hst₁, hpa₁, _, _⟩ := hag₁
  have hnoFault : IsFault ad₁ = false := by unfold IsFault; rw [hst₁]; rfl
  -- Step 3: post-translation draws (seed bool, transferAtomic = true, initStatus)
  obtain ⟨l₁, b₁, b₂, hlb₁, hlb₂, fb₁, fb₂, hbocc⟩ := occ_pair (site := 1632) hmocc
  obtain ⟨seed, hsd₁, hsd₂⟩ := undefBool_pair l₁ (fb₁.2.2.2.1.trans (hmcs.trans fb₂.2.2.2.1.symm))
  have hta : ∀ st : State, transferAtomic pc ad₁ acc true false seed st = .ok true st := by
    intro st; unfold transferAtomic
    split
    · rfl
    · split
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl
      · rfl
  obtain ⟨l₂, q₁, q₂, hlc₁, hlc₂, fc₁, fc₂, hqocc⟩ := occ_pair (site := 1633) hbocc
  obtain ⟨initSt, hqs₁, hqs₂⟩ := undefPMRS_pair l₂
    (fc₁.2.2.2.1.trans (fb₁.2.2.2.1.trans (hmcs.trans (fb₂.2.2.2.1.symm.trans fc₂.2.2.2.1.symm))))
  have hfr₁ : Frame m₁ q₁ := fb₁.trans fc₁
  have hfr₂ : Frame m₂ q₂ := fb₂.trans fc₂
  -- Helper: reduce AArch64_MemSingle_read__1 pc 4 acc true false up to readSinglePhysical
  have hprefix : ∀ (s p m b q : State) (evs : List Event)
      (f : Frame s p) (hlse2 : featureAt s.regs .FEAT_LSE2 = true) (I : InScope s pc acc c)
      (walk : FrameUpd c.ee (leafBase acc (translate c (memOf p) (accessOf acc true) pc) p)
        m evs upd)
      (hl : (occLabel 1631 : SailM ChoiceLabel) s = .ok l₀ p)
      (hv : undefined_bitvector_at l₀ (Sail.Int.toNatChecked ((4 : Int) * 8)) p = .ok initV p)
      (htr : AArch64_TranslateAddress pc acc true (4 : Int) p = .ok ad₁ m)
      (hlb : (occLabel 1632 : SailM ChoiceLabel) m = .ok l₁ b)
      (hsd : undefined_bool_at l₁ () b = .ok seed b)
      (hlc : (occLabel 1633 : SailM ChoiceLabel) b = .ok l₂ q)
      (hqs : undefined_PhysMemRetStatus l₂ () q = .ok initSt q),
      AArch64_MemSingle_read__1 pc 4 acc true false s =
        readSinglePhysical ad₁ 4 acc true false true initSt
          (Sail.BitVec.castWidth (m := 4 * 8) initV) q := by
    intro s p m b q evs f hlse2 I walk hl hv htr hlb hsd hlc hqs
    unfold AArch64_MemSingle_read__1
    rw [bind_okS (show ArmFull.assert _ _ s = .ok () s by rfl)]
    rw [bind_okS (show (do let l ← occLabel 1631; Sail.BitVec.castWidth (m := 4 * 8) <$>
        undefined_bitvector_at l (Sail.Int.toNatChecked ((4 : Int) * 8))) s =
        .ok (Sail.BitVec.castWidth initV) p by
      simp only [bind, EStateM.bind, hl, Functor.map, EStateM.map, hv])]
    rw [bind_okS (show HaveLSE2Ext () p = .ok true p by
      rw [HaveLSE2Ext, feature_run, f.1, hlse2])]
    simp only [↓reduceIte]
    rw [bind_okS (show (do let v ← AllInAlignedQuantity pc 4 16; ArmFull.assert v _) p = .ok () p by
      unfold AllInAlignedQuantity
      simp only [bind_assoc]
      rw [bind_okS (show ArmFull.assert _ _ p = .ok () p by rfl)]
      simp only [bind, EStateM.bind, pure, EStateM.pure]
      rw [show (Align_bits (BitVec.subInt (BitVec.addInt pc 4) 1) 16 == Align_bits pc 16) = true
        from qty]; rfl)]
    rw [bind_okS (show (do let e ← HaveMTE2Ext (); pure (e && acc.tagchecked)) p = .ok false p by
      rw [bind_okS (show HaveMTE2Ext () p = .ok (featureAt p.regs .FEAT_MTE2) p by
        rw [HaveMTE2Ext, feature_run])]
      simp only [htag, Bool.and_false, pure, EStateM.pure])]
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    have htr' : AArch64_TranslateAddress pc acc true (↑(4 : Nat) : Int) p = .ok ad₁ m := htr
    rw [bind_okS htr']
    simp only [hnoFault, Bool.false_eq_true, ↓reduceIte]
    rw [bind_okS (show HaveTME () m = .ok (featureAt m.regs .FEAT_TME) m by
      rw [HaveTME, feature_run])]
    simp only [htx, Bool.false_eq_true, ↓reduceIte, pure_bind, ite_self]
    rw [bind_okS (show (do let e ← HaveMTE2Ext (); pure (e && acc.tagchecked)) m = .ok false m by
      rw [bind_okS (show HaveMTE2Ext () m = .ok (featureAt m.regs .FEAT_MTE2) m by
        rw [HaveMTE2Ext, feature_run])]
      simp only [htag, Bool.and_false, pure, EStateM.pure])]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hspe_m : m.regs.bank_Bool .SPESampleInFlight = false := by
      rw [walk.1]
      have hsp0 : p.regs.bank_Bool .SPESampleInFlight = false := by rw [f.1]; exact I.noSPE
      unfold leafBase; cases (translate c (memOf p) (accessOf acc true) pc).leaf with
      | none => exact hsp0
      | some _ =>
        unfold regsAt igp
        by_cases h : (acc.acctype == .AccessType_IFETCH) = true <;>
          simpa [h, Register.InGuardedPage, Regs.ref_Bool] using hsp0
    rw [bind_okS (show readReg Register.SPESampleInFlight m = .ok false m by
      exact congrArg (fun b => EStateM.Result.ok b m) hspe_m)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [bind_okS (show (do let l ← occLabel 1632; undefined_bool_at l ()) m = .ok seed b by
      simp only [bind, EStateM.bind, hlb, hsd])]
    change (transferAtomic pc ad₁ acc true false seed >>= _) b = _
    rw [bind_okS (hta b)]
    rw [bind_okS (show (do let l ← occLabel 1633; undefined_PhysMemRetStatus l ()) b =
        .ok initSt q by simp only [bind, EStateM.bind, hlc, hqs])]
    rfl
  have hp₁ := hprefix s₁ p₁ m₁ b₁ q₁ evs₁ f₁ hlse2₁ I₁ walk₁ hl₁ hv₁ htr₁ hlb₁ hsd₁ hlc₁ hqs₁
  have hp₂ := hprefix s₂ p₂ m₂ b₂ q₂ evs₂ f₂ hlse2₂ I₂ walk₂ hl₂ hv₂ htr₂ hlb₂ hsd₂ hlc₂ hqs₂
  -- Step 4: single 4-byte PhysMemRead on public backed code memory -> equal word!
  have hreg₀ : isMMIO ad₁.paddress.address.toNat = false := by
    rw [hpa₁]; simpa only [Nat.add_zero] using (hcode 0 (by omega)).1
  have hqmem₁ : q₁.mem = applyUpdate c.ee s₁.mem upd := by
    rw [hfr₁.2.1, walk₁.2.1, hlb_mem, f₁.2.1]
  have hqmem₂ : q₂.mem = applyUpdate c.ee s₂.mem upd := by
    rw [hfr₂.2.1, walk₂.2.1, hlb_mem, f₂.2.1]
  have hpairMem : ∀ i < 4, ∃ b, q₁.mem.get? (ad₁.paddress.address.toNat + i) = some b ∧
      q₂.mem.get? (ad₁.paddress.address.toNat + i) = some b := by
    intro i hi
    rw [hqmem₁, hqmem₂, hpa₁]
    obtain ⟨_, hpub, hsome⟩ := hcode i hi
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hsome
    refine ⟨b, hb, ?_⟩
    rw [← hb]
    exact (applyUpdate_get?_agree_raw c.ee (hmem (pa + i) hpub) upd).symm
  obtain ⟨r, hpmr₁, hpmr₂, hnf⟩ := physMemRead_pair (acc := acc) hreg₀ hpairMem
  let rdEv : Event := .memRead ad₁.paddress.address.toNat 4 (some ad₁.vaddress.toNat)
    (AccessDescriptor_to_Access_kind acc) false
  have hrun₁ : AArch64_MemSingle_read pc 4 acc true s₁ =
      .ok (Sail.BitVec.castWidth r.2) { q₁ with events := q₁.events.push rdEv } := by
    unfold AArch64_MemSingle_read
    simp only [Functor.map, EStateM.map, hp₁]
    unfold readSinglePhysical
    simp only [↓reduceIte, bind, EStateM.bind, Functor.map, EStateM.map, hpmr₁, hnf,
      Bool.false_eq_true, pure, EStateM.pure, Sail.BitVec.castWidth_eq]; rfl
  have hrun₂ : AArch64_MemSingle_read pc 4 acc true s₂ =
      .ok (Sail.BitVec.castWidth r.2) { q₂ with events := q₂.events.push rdEv } := by
    unfold AArch64_MemSingle_read
    simp only [Functor.map, EStateM.map, hp₂]
    unfold readSinglePhysical
    simp only [↓reduceIte, bind, EStateM.bind, Functor.map, EStateM.map, hpmr₂, hnf,
      Bool.false_eq_true, pure, EStateM.pure, Sail.BitVec.castWidth_eq]; rfl
  refine ⟨Sail.BitVec.castWidth r.2, { q₁ with events := q₁.events.push rdEv },
    { q₂ with events := q₂.events.push rdEv }, evs₁ ++ [rdEv], evs₂ ++ [rdEv],
    hrun₁, hrun₂, ?_, ?_, ?_, ?_, ?_,
    hfr₁.2.2.2.1.trans (walk₁.2.2.2.1.trans ((hlb_cs _ _).trans f₁.2.2.2.1)),
    hfr₂.2.2.2.1.trans (walk₂.2.2.2.1.trans ((hlb_cs _ _).trans f₂.2.2.2.1)),
    hqocc, hqmem₁, hqmem₂⟩
  · simp only [Array.toList_push, hfr₁.2.2.1, hev1, f₁.2.2.1, List.append_assoc]
  · simp only [Array.toList_push, hfr₂.2.2.1, hev2, f₂.2.2.1, List.append_assoc]
  · simp only [List.map_append, hevEq]
  · rw [hfr₁.1, walk₁.1, hmem₁, haccess]
    exact hlb_regs_eq p₁ s₁ _ f₁.1
  · rw [hfr₂.1, walk₂.1, hmem₂, haccess, htrMemEq]
    exact hlb_regs_eq p₂ s₂ _ f₂.1

/-- Compatibility wrapper for `ifetchSingleRead_pair_weak` under `UserContentRegsEq`. -/
theorem ifetchSingleRead_pair
    {s₁ s₂ : State} {pc : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    {pubMem : Nat → Prop} {pa : Nat} {upd : Option LeafUpdate}
    (haligned : pc.toNat % 4 = 0)
    (hreg : runVal (TranslationRegime EL0) s₁ = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s₁.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s₁.regs) = 0#1)
    (htlb : Register.__tlb_enabled.get s₁.regs = false)
    (hrme : featureAt s₁.regs .FEAT_RME = false)
    (huregs : UserContentRegsEq s₁.regs s₂.regs)
    (hcs : s₁.choiceState = s₂.choiceState)
    (hocc : s₁.choiceOcc = s₂.choiceOcc)
    (hmem : ∀ a, pubMem a → s₁.mem.get? a = s₂.mem.get? a)
    (htab : ∀ a ∈ (translate c (memOf s₁) fetchAccess pc).reads, ∀ i < 8, pubMem (a + i))
    (hifetch : acc.acctype = .AccessType_IFETCH)
    (haccess : accessOf acc true = fetchAccess)
    (htag : acc.tagchecked = false)
    (htx : acc.transactional = false)
    (I₁ : InScope s₁ pc acc c) (I₂ : InScope s₂ pc acc c)
    (hlse2₁ : featureAt s₁.regs .FEAT_LSE2 = true)
    (hlse2₂ : featureAt s₂.regs .FEAT_LSE2 = true)
    (hok : okResult (translate c (memOf s₁) fetchAccess pc) = some (pa, upd))
    (hcode : ∀ i < 4, isMMIO (pa + i) = false ∧ pubMem (pa + i) ∧
      ((applyUpdate c.ee s₁.mem upd).get? (pa + i)).isSome) :
    ∃ (w : BitVec 32) (t₁ t₂ : State) (es₁ es₂ : List Event),
      AArch64_MemSingle_read pc 4 acc true s₁ = .ok w t₁ ∧
      AArch64_MemSingle_read pc 4 acc true s₂ = .ok w t₂ ∧
      t₁.events.toList = s₁.events.toList ++ es₁ ∧
      t₂.events.toList = s₂.events.toList ++ es₂ ∧
      es₁.map eraseValue = es₂.map eraseValue ∧
      t₁.regs = (leafBase acc (translate c (memOf s₁) fetchAccess pc) s₁).regs ∧
      t₂.regs = (leafBase acc (translate c (memOf s₁) fetchAccess pc) s₂).regs ∧
      t₁.choiceState = s₁.choiceState ∧ t₂.choiceState = s₂.choiceState ∧
      t₁.choiceOcc = t₂.choiceOcc ∧
      t₁.mem = applyUpdate c.ee s₁.mem upd ∧
      t₂.mem = applyUpdate c.ee s₂.mem upd :=
  ifetchSingleRead_pair_weak haligned hreg hmde hhde htlb hrme
    (WalkCongr.walkRegsEq_of_userContentRegsEq huregs) hcs hocc hmem htab hifetch haccess htag htx
    I₁ I₂ hlse2₁ hlse2₂ hok hcode

/-! ## Top-level two-run pairing for `__FetchInstr s.regs._PC` -/

private theorem alignedPC_exact (s : State) (aligned : s.regs._PC.toNat % 4 = 0) :
    AArch64_CheckPCAlignment () s = .ok () s := by
  unfold AArch64_CheckPCAlignment
  have low : (Sail.BitVec.castWidth (Sail.BitVec.extractLsb s.regs._PC 1 0) : BitVec 2) = 0#2 := by
    apply BitVec.eq_of_toNat_eq
    rw [castWidth_toNat _ rfl, sextract_toNat]
    simpa using aligned
  simp only [Bind.bind, EStateM.bind, IsaWitness.Std.thisInstrAddr_run,
    low, bne_self_eq_false, Bool.false_eq_true, ite_false, Pure.pure, EStateM.pure]

private theorem legalFetch_exact (s : State) (legal : s.regs.PSTATE.IL = 0#1) :
    AArch64_CheckIllegalState () s = .ok () s := by
  have h : Runs (AArch64_CheckIllegalState ()) s (fun _ t => t = s) := by
    unfold AArch64_CheckIllegalState
    refine Runs.bind (Runs.quiet (by unfold undefined_ExceptionRecord; quiet_tac) fun _ => ?_)
    refine Runs.bind (Runs.quiet (Quiet.boolAt _) fun _ => ?_)
    refine Runs.bind (Runs.quiet (Quiet.intAt _) fun _ => ?_)
    refine Runs.bind ⟨s.regs.PSTATE, s, rfl, ?_⟩
    simp only [legal, BitVec.reduceBEq, Bool.false_eq_true, ite_false]
    exact Runs.pure rfl
  obtain ⟨v, t, run, rfl⟩ := h
  cases v
  exact run

private theorem afterQuiet_exact {α β : Type} {m : SailM α} {k : α → SailM β} {s : State}
    {P : EStateM.Result (Sail.Error ArmFull.exception) State β → Prop}
    (quiet : Quiet m) (next : ∀ v, P (k v s)) : P ((m >>= k) s) := by
  obtain ⟨v, h⟩ := quiet s
  rw [bind_okS h]
  exact next v

private theorem fetchInstr_exact_of_parts (s : State) (aligned : s.regs._PC.toNat % 4 = 0)
    {acc : AccessDescriptor} {created u t : State} {w : BitVec 32}
    (hcreate : CreateAccDescIFetch () s = .ok acc created)
    (hstep : CheckSoftwareStep ()
      { created with regs := Register.BTypeCompatible.set false created.regs } = .ok () u)
    (ha64 : u.regs.PSTATE.nRW = 0#1)
    (hpc : u.regs._PC = s.regs._PC)
    (hread : AArch64_MemSingle_read s.regs._PC 4 acc true u = .ok w t)
    (hlegal : t.regs.PSTATE.IL = 0#1) :
    (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, w) t := by
  let goal (r : EStateM.Result (Sail.Error ArmFull.exception) State (__InstrEnc × BitVec 32)) :=
    r = .ok (.__A64, w) t
  change goal ((__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s)
  unfold __FetchInstr
  refine afterQuiet_exact (P := goal) (Quiet.bv _ _) fun _ => ?_
  refine afterQuiet_exact (P := goal) (Quiet.bv _ _) fun _ => ?_
  refine afterQuiet_exact (P := goal) (Quiet.boolAt _) fun _ => ?_
  refine afterQuiet_exact (P := goal) (by unfold undefined___InstrEnc; quiet_tac) fun _ => ?_
  refine afterQuiet_exact (P := goal) (Quiet.bv _ _) fun _ => ?_
  rw [bind_okS hcreate]
  rw [bind_okS (show SetBTypeCompatible false created =
    .ok () { created with regs := Register.BTypeCompatible.set false created.regs } from rfl)]
  rw [bind_okS hstep]
  rw [bind_okS (show readReg Register.PSTATE u = .ok u.regs.PSTATE u from rfl)]
  simp only [ha64, beq_self_eq_true, ite_true]
  rw [bind_okS (alignedPC_exact u (by rwa [hpc]))]
  rw [bind_okS (show PC_read () u = .ok u.regs._PC u from rfl), hpc]
  rw [bind_okS hread]
  rw [bind_okS (legalFetch_exact t hlegal)]
  rfl

/-- Register update of `__FetchInstr` on normal return: sets `BTypeCompatible := false`,
`__InstructionStep := false`, and (when `leaf` is present) `InGuardedPage := gp`. -/
def fetchInstrRegs (r : Regs) (gp : Option Bool) : Regs :=
  let r1 := Register.__InstructionStep.set false (Register.BTypeCompatible.set false r)
  match gp with
  | none => r1
  | some b => Register.InGuardedPage.set b r1

/-- Guarded-page bit written to `InGuardedPage` by a leaf fetch translation. -/
def fetchInstrGp (R : Translate.Result) : Option Bool :=
  match R.leaf with
  | none => none
  | some (_, _, d, _) => some d[50]

/-- `fetchInstrRegs _ none` preserves `UserContentRegsEq`. -/
theorem userContentRegsEq_fetchInstrRegs_none {r₁ r₂ : Regs} (h : UserContentRegsEq r₁ r₂) :
    UserContentRegsEq (fetchInstrRegs r₁ none) (fetchInstrRegs r₂ none) :=
  userContentRegsEq_set_step (userContentRegsEq_set_btype h false) false

/-- Top-level model-level two-run pairing for `__FetchInstr s.regs._PC` on backed public code
memory under AArch64 EL0 with software step off, requiring only `WalkRegsEq` (O11). -/
theorem fetchInstr_pair_weak
    {s₁ s₂ : State} {c : Cfg} {acc₁ acc₂ : AccessDescriptor}
    {pubMem : Nat → Prop} {pa : Nat} {upd : Option LeafUpdate}
    (hpcEq : s₁.regs._PC = s₂.regs._PC)
    (haligned : s₁.regs._PC.toNat % 4 = 0)
    (ha64₁ : s₁.regs.PSTATE.nRW = 0#1) (ha64₂ : s₂.regs.PSTATE.nRW = 0#1)
    (hil₁ : s₁.regs.PSTATE.IL = 0#1) (hil₂ : s₂.regs.PSTATE.IL = 0#1)
    (hel₁ : s₁.regs.PSTATE.EL = EL0) (hel₂ : s₂.regs.PSTATE.EL = EL0)
    (ha₁ : noAArch32Above s₁.regs) (ha₂ : noAArch32Above s₂.regs)
    (hv₁ : SecurityEncodingValid s₁.regs) (hv₂ : SecurityEncodingValid s₂.regs)
    (hns₁ : security0 s₁.regs = .SS_NonSecure) (hns₂ : security0 s₂.regs = .SS_NonSecure)
    (hss₁ : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s₁.regs) = 0#1)
    (hss₂ : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s₂.regs) = 0#1)
    (hacc₁ : ifetchAcc s₁ = some acc₁) (hacc₂ : ifetchAcc s₂ = some acc₂)
    (hc_el20 : c.regime = .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s₁.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s₁.regs) = 0#1)
    (htlb : Register.__tlb_enabled.get s₁.regs = false)
    (hrme : featureAt s₁.regs .FEAT_RME = false)
    (hwregs : WalkCongr.WalkRegsEq s₁.regs s₂.regs)
    (hcs : s₁.choiceState = s₂.choiceState)
    (hocc : s₁.choiceOcc = s₂.choiceOcc)
    (hmem : ∀ a, pubMem a → s₁.mem.get? a = s₂.mem.get? a)
    (htab : ∀ a ∈ (translate c (memOf s₁) fetchAccess s₁.regs._PC).reads,
      ∀ i < 8, pubMem (a + i))
    (hifetch : acc₁.acctype = .AccessType_IFETCH)
    (I₁ : InScope ({ s₁ with regs := fetchInstrRegs s₁.regs none }) s₁.regs._PC acc₁ c)
    (I₂ : InScope ({ s₂ with regs := fetchInstrRegs s₂.regs none }) s₁.regs._PC acc₂ c)
    (hlse2₁ : featureAt s₁.regs .FEAT_LSE2 = true)
    (hlse2₂ : featureAt s₂.regs .FEAT_LSE2 = true)
    (hok : okResult (translate c (memOf s₁) fetchAccess s₁.regs._PC) = some (pa, upd))
    (hcode : ∀ i < 4, isMMIO (pa + i) = false ∧ pubMem (pa + i) ∧
      ((applyUpdate c.ee s₁.mem upd).get? (pa + i)).isSome) :
    ∃ (w : BitVec 32) (t₁ t₂ : State) (es₁ es₂ : List Event),
      (__FetchInstr s₁.regs._PC : SailM (__InstrEnc × BitVec 32)) s₁ = .ok (.__A64, w) t₁ ∧
      (__FetchInstr s₂.regs._PC : SailM (__InstrEnc × BitVec 32)) s₂ = .ok (.__A64, w) t₂ ∧
      t₁.events.toList = s₁.events.toList ++ es₁ ∧
      t₂.events.toList = s₂.events.toList ++ es₂ ∧
      es₁.map eraseValue = es₂.map eraseValue ∧
      t₁.regs = fetchInstrRegs s₁.regs
        (fetchInstrGp (translate c (memOf s₁) fetchAccess s₁.regs._PC)) ∧
      t₂.regs = fetchInstrRegs s₂.regs
        (fetchInstrGp (translate c (memOf s₁) fetchAccess s₁.regs._PC)) ∧
      t₁.choiceState = s₁.choiceState ∧ t₂.choiceState = s₂.choiceState ∧
      t₁.choiceOcc = t₂.choiceOcc ∧
      t₁.mem = applyUpdate c.ee s₁.mem upd ∧
      t₂.mem = applyUpdate c.ee s₂.mem upd := by
  -- Step 1: CreateAccDescIFetch () on both runs (Frame + Checked)
  obtain ⟨a₁, cr₁, hcr₁, ha₁Eq, fcr₁, haccess, htag, htx⟩ := ifetchAcc_run hacc₁
  rw [ha₁Eq] at hcr₁ haccess htag htx
  obtain ⟨a₂, cr₂, hcr₂, ha₂Eq, fcr₂, _, _, _⟩ := ifetchAcc_run hacc₂
  rw [ha₂Eq] at hcr₂
  obtain ⟨haccEq, hcrocc⟩ := pair_of_walkCongr_checked congrCreateAccDescIFetch_local
    checkedCreateAccDescIFetch trivial hwregs hcs hocc hcr₁ hcr₂ fcr₁.2.2.1
  subst haccEq
  -- Step 2: SetBTypeCompatible false + CheckSoftwareStep () on both runs
  let b₁ : State := { cr₁ with regs := Register.BTypeCompatible.set false cr₁.regs }
  let b₂ : State := { cr₂ with regs := Register.BTypeCompatible.set false cr₂.regs }
  have hb₁_regs : b₁.regs = Register.BTypeCompatible.set false s₁.regs := by
    simp only [b₁, fcr₁.1]
  have hb₂_regs : b₂.regs = Register.BTypeCompatible.set false s₂.regs := by
    simp only [b₂, fcr₂.1]
  have hsetB_el : ∀ r, (Register.BTypeCompatible.set false r).PSTATE = r.PSTATE := fun _ => rfl
  have hsetB_no32 : ∀ r, noAArch32Above r →
      noAArch32Above (Register.BTypeCompatible.set false r) := fun _ h => h
  have hsetB_secV : ∀ r, SecurityEncodingValid r →
      SecurityEncodingValid (Register.BTypeCompatible.set false r) := fun _ h => h
  have hsetB_sec0 : ∀ r, security0 (Register.BTypeCompatible.set false r) = security0 r :=
    fun _ => rfl
  have hsetB_mdscr : ∀ r, Register.MDSCR_EL1.get (Register.BTypeCompatible.set false r) =
      Register.MDSCR_EL1.get r := fun _ => rfl
  obtain ⟨⟨⟩, u₁, hstep₁, fu₁⟩ := checkSoftwareStep_off b₁ (by rw [hb₁_regs, hsetB_el]; exact hel₁)
    (by rw [hb₁_regs]; exact hsetB_no32 _ ha₁) (by rw [hb₁_regs]; exact hsetB_secV _ hv₁)
    (by rw [hb₁_regs, hsetB_sec0]; exact hns₁) (by rw [hb₁_regs, hsetB_mdscr]; exact hss₁)
  obtain ⟨⟨⟩, u₂, hstep₂, fu₂⟩ := checkSoftwareStep_off b₂ (by rw [hb₂_regs, hsetB_el]; exact hel₂)
    (by rw [hb₂_regs]; exact hsetB_no32 _ ha₂) (by rw [hb₂_regs]; exact hsetB_secV _ hv₂)
    (by rw [hb₂_regs, hsetB_sec0]; exact hns₂) (by rw [hb₂_regs, hsetB_mdscr]; exact hss₂)
  have huocc : u₁.choiceOcc = u₂.choiceOcc :=
    checkSoftwareStep_off_occ_weak (s₁ := b₁) (s₂ := b₂) (u₁ := u₁) (u₂ := u₂)
      (walkRegsEq_set_btype_local (fcr₁.1.symm ▸ fcr₂.1.symm ▸ hwregs) false)
      (fcr₁.2.2.2.1.trans (hcs.trans fcr₂.2.2.2.1.symm)) hcrocc
      (by rw [hb₁_regs]; exact (hsetB_no32 _ ha₁).2.1)
      (by rw [hb₁_regs, hsetB_mdscr]; exact hss₁) hstep₁ hstep₂ fu₁.2.2.1 fu₂.2.2.1
  have hu₁_regs : u₁.regs = fetchInstrRegs s₁.regs none := by rw [fu₁.1, hb₁_regs]; rfl
  have hu₂_regs : u₂.regs = fetchInstrRegs s₂.regs none := by rw [fu₂.1, hb₂_regs]; rfl
  have hu₁_mem : u₁.mem = s₁.mem := by rw [fu₁.2.1]; exact fcr₁.2.1
  have hu₂_mem : u₂.mem = s₂.mem := by rw [fu₂.2.1]; exact fcr₂.2.1
  have hu₁_ev : u₁.events = s₁.events := by rw [fu₁.2.2.1]; exact fcr₁.2.2.1
  have hu₂_ev : u₂.events = s₂.events := by rw [fu₂.2.2.1]; exact fcr₂.2.2.1
  have hu₁_cs : u₁.choiceState = s₁.choiceState := by rw [fu₁.2.2.2.1]; exact fcr₁.2.2.2.1
  have hu₂_cs : u₂.choiceState = s₂.choiceState := by rw [fu₂.2.2.2.1]; exact fcr₂.2.2.2.1
  -- Step 3: AArch64_MemSingle_read s₁.regs._PC 4 acc true on u₁, u₂
  have hu_reg : runVal (TranslationRegime EL0) u₁ = some .Regime_EL20 := by
    obtain ⟨_, hF⟩ := cfgAt_facts (inScope_same_regs_mem I₁ hu₁_regs hu₁_mem).cfg
    exact hc_el20 ▸ hF.regime
  have hrme_none : ∀ r : Regs,
      featureAt (fetchInstrRegs r none) .FEAT_RME = featureAt r .FEAT_RME :=
    fun _ => rfl
  have hlse2_none : ∀ r : Regs,
      featureAt (fetchInstrRegs r none) .FEAT_LSE2 = featureAt r .FEAT_LSE2 :=
    fun _ => rfl
  have hu_mde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get u₁.regs) = 0#1 := by
    rw [hu₁_regs]; exact hmde
  have hu_hde : _get_EDSCR_Type_HDE (Register._EDSCR.get u₁.regs) = 0#1 := by
    rw [hu₁_regs]; exact hhde
  have hu_tlb : Register.__tlb_enabled.get u₁.regs = false := by
    rw [hu₁_regs]
    simpa [fetchInstrRegs, Register.__tlb_enabled, Register.__InstructionStep,
      Register.BTypeCompatible, Regs.ref_Bool] using htlb
  have hu_rme : featureAt u₁.regs .FEAT_RME = false := by
    rw [hu₁_regs, hrme_none]; exact hrme
  have hu_wregs : WalkCongr.WalkRegsEq u₁.regs u₂.regs := by
    rw [hu₁_regs, hu₂_regs]
    exact walkRegsEq_set_step_local (walkRegsEq_set_btype_local hwregs false) false
  have hu_mem : ∀ a, pubMem a → u₁.mem.get? a = u₂.mem.get? a := by
    intro a ha; rw [hu₁_mem, hu₂_mem]; exact hmem a ha
  have hu_memOf : memOf u₁ = memOf s₁ := by unfold memOf; rw [hu₁_mem]
  have hI₁' : InScope u₁ s₁.regs._PC acc₁ c :=
    inScope_same_regs_mem I₁ hu₁_regs hu₁_mem
  have hI₂' : InScope u₂ s₁.regs._PC acc₁ c :=
    inScope_same_regs_mem I₂ hu₂_regs hu₂_mem
  have hu_lse2₁ : featureAt u₁.regs .FEAT_LSE2 = true := by
    rw [hu₁_regs, hlse2_none]; exact hlse2₁
  have hu_lse2₂ : featureAt u₂.regs .FEAT_LSE2 = true := by
    rw [hu₂_regs, hlse2_none]; exact hlse2₂
  obtain ⟨w, t₁, t₂, es₁, es₂, hread₁, hread₂, hev₁, hev₂, hevEq, htregs₁, htregs₂,
      htcs₁, htcs₂, htocc, htmem₁, htmem₂⟩ :=
    ifetchSingleRead_pair_weak haligned hu_reg hu_mde hu_hde hu_tlb hu_rme hu_wregs
      (hu₁_cs.trans (hcs.trans hu₂_cs.symm)) huocc hu_mem (hu_memOf ▸ htab)
      hifetch haccess htag htx hI₁' hI₂' hu_lse2₁ hu_lse2₂ (hu_memOf ▸ hok) (hu₁_mem ▸ hcode)
  -- Identify the leaf's gp bit (same in both runs!)
  let R := translate c (memOf s₁) fetchAccess s₁.regs._PC
  let gp : Option Bool := fetchInstrGp R
  have hleafRegs : ∀ (u s : State), u.regs = fetchInstrRegs s.regs none →
      (leafBase acc₁ R u).regs = fetchInstrRegs s.regs gp := by
    intro u s hu
    unfold leafBase gp fetchInstrGp
    cases hR : R.leaf with
    | none => exact hu
    | some q =>
      rcases q with ⟨_, _, d, _⟩
      simp only [regsAt, igp, hifetch, hu, fetchInstrRegs]; rfl
  have ht₁_regs : t₁.regs = fetchInstrRegs s₁.regs gp := by
    rw [htregs₁, hu_memOf]; exact hleafRegs u₁ s₁ hu₁_regs
  have ht₂_regs : t₂.regs = fetchInstrRegs s₂.regs gp := by
    rw [htregs₂, hu_memOf]; exact hleafRegs u₂ s₂ hu₂_regs
  have hIL_fetch : ∀ r g, (fetchInstrRegs r g).PSTATE.IL = r.PSTATE.IL := by
    intro r g; unfold fetchInstrRegs; cases g <;> rfl
  -- Step 4: compose into exact __FetchInstr runs
  have hfi₁ := fetchInstr_exact_of_parts s₁ haligned hcr₁ hstep₁
    (by rw [hu₁_regs]; exact ha64₁) (by rw [hu₁_regs]; rfl) hread₁
    (by rw [ht₁_regs, hIL_fetch]; exact hil₁)
  have hfi₂ := fetchInstr_exact_of_parts s₂ (hpcEq ▸ haligned) hcr₂ hstep₂
    (by rw [hu₂_regs]; exact ha64₂) (by rw [hu₂_regs]; rfl) (hpcEq ▸ hread₂)
    (by rw [ht₂_regs, hIL_fetch]; exact hil₂)
  refine ⟨w, t₁, t₂, es₁, es₂, hfi₁, hfi₂, ?_, ?_, hevEq, ht₁_regs, ht₂_regs,
    htcs₁.trans hu₁_cs, htcs₂.trans hu₂_cs, htocc, ?_, ?_⟩
  · rw [hev₁, hu₁_ev]
  · rw [hev₂, hu₂_ev]
  · rw [htmem₁, hu₁_mem]
  · rw [htmem₂, hu₂_mem]

/-- Compatibility wrapper for `fetchInstr_pair_weak` under `UserContentRegsEq`. -/
theorem fetchInstr_pair
    {s₁ s₂ : State} {c : Cfg} {acc₁ acc₂ : AccessDescriptor}
    {pubMem : Nat → Prop} {pa : Nat} {upd : Option LeafUpdate}
    (hpcEq : s₁.regs._PC = s₂.regs._PC)
    (haligned : s₁.regs._PC.toNat % 4 = 0)
    (ha64₁ : s₁.regs.PSTATE.nRW = 0#1) (ha64₂ : s₂.regs.PSTATE.nRW = 0#1)
    (hil₁ : s₁.regs.PSTATE.IL = 0#1) (hil₂ : s₂.regs.PSTATE.IL = 0#1)
    (hel₁ : s₁.regs.PSTATE.EL = EL0) (hel₂ : s₂.regs.PSTATE.EL = EL0)
    (ha₁ : noAArch32Above s₁.regs) (ha₂ : noAArch32Above s₂.regs)
    (hv₁ : SecurityEncodingValid s₁.regs) (hv₂ : SecurityEncodingValid s₂.regs)
    (hns₁ : security0 s₁.regs = .SS_NonSecure) (hns₂ : security0 s₂.regs = .SS_NonSecure)
    (hss₁ : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s₁.regs) = 0#1)
    (hss₂ : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s₂.regs) = 0#1)
    (hacc₁ : ifetchAcc s₁ = some acc₁) (hacc₂ : ifetchAcc s₂ = some acc₂)
    (hc_el20 : c.regime = .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s₁.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s₁.regs) = 0#1)
    (htlb : Register.__tlb_enabled.get s₁.regs = false)
    (hrme : featureAt s₁.regs .FEAT_RME = false)
    (huregs : UserContentRegsEq s₁.regs s₂.regs)
    (hcs : s₁.choiceState = s₂.choiceState)
    (hocc : s₁.choiceOcc = s₂.choiceOcc)
    (hmem : ∀ a, pubMem a → s₁.mem.get? a = s₂.mem.get? a)
    (htab : ∀ a ∈ (translate c (memOf s₁) fetchAccess s₁.regs._PC).reads,
      ∀ i < 8, pubMem (a + i))
    (hifetch : acc₁.acctype = .AccessType_IFETCH)
    (I₁ : InScope ({ s₁ with regs := fetchInstrRegs s₁.regs none }) s₁.regs._PC acc₁ c)
    (I₂ : InScope ({ s₂ with regs := fetchInstrRegs s₂.regs none }) s₁.regs._PC acc₂ c)
    (hlse2₁ : featureAt s₁.regs .FEAT_LSE2 = true)
    (hlse2₂ : featureAt s₂.regs .FEAT_LSE2 = true)
    (hok : okResult (translate c (memOf s₁) fetchAccess s₁.regs._PC) = some (pa, upd))
    (hcode : ∀ i < 4, isMMIO (pa + i) = false ∧ pubMem (pa + i) ∧
      ((applyUpdate c.ee s₁.mem upd).get? (pa + i)).isSome) :
    ∃ (w : BitVec 32) (t₁ t₂ : State) (es₁ es₂ : List Event),
      (__FetchInstr s₁.regs._PC : SailM (__InstrEnc × BitVec 32)) s₁ = .ok (.__A64, w) t₁ ∧
      (__FetchInstr s₂.regs._PC : SailM (__InstrEnc × BitVec 32)) s₂ = .ok (.__A64, w) t₂ ∧
      t₁.events.toList = s₁.events.toList ++ es₁ ∧
      t₂.events.toList = s₂.events.toList ++ es₂ ∧
      es₁.map eraseValue = es₂.map eraseValue ∧
      t₁.regs = fetchInstrRegs s₁.regs
        (fetchInstrGp (translate c (memOf s₁) fetchAccess s₁.regs._PC)) ∧
      t₂.regs = fetchInstrRegs s₂.regs
        (fetchInstrGp (translate c (memOf s₁) fetchAccess s₁.regs._PC)) ∧
      t₁.choiceState = s₁.choiceState ∧ t₂.choiceState = s₂.choiceState ∧
      t₁.choiceOcc = t₂.choiceOcc ∧
      t₁.mem = applyUpdate c.ee s₁.mem upd ∧
      t₂.mem = applyUpdate c.ee s₂.mem upd :=
  fetchInstr_pair_weak hpcEq haligned ha64₁ ha64₂ hil₁ hil₂ hel₁ hel₂ ha₁ ha₂ hv₁ hv₂ hns₁ hns₂
    hss₁ hss₂ hacc₁ hacc₂ hc_el20 hmde hhde htlb hrme
    (WalkCongr.walkRegsEq_of_userContentRegsEq huregs) hcs hocc hmem htab hifetch I₁ I₂
    hlse2₁ hlse2₂ hok hcode

end IsaWitness.ModelIface.Step.TwoRun
