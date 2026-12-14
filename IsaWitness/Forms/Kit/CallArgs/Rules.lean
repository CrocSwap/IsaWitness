module
public import IsaWitness.Forms.Kit.Raises.Rules
public import IsaWitness.Cycle.Interface.S3.CensusDefs

/-!
# Call-argument rules for the kit control heads (cycle-design S3 V2: per-form `callArgs_ok`)

Proves `Prog.CallArgs @CensusEncQV2 G p` via opaque 1-argument `CA0 p` (`G := fun _ => True`)
and guard-carrying `CA G p`. Control heads (`checkEL3`, `checkCptr`, `checkFpen`, `checkStreaming`,
`checkAdvSimd`) discharge their internal EL2/EL3 trap guards once here, so callers stay at `CA0`.
-/

open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Forms

namespace IsaWitness.Forms.Kit.CallArgs.Rules
public section

def CA (G : Model.Regs → Prop) (p : Prog) : Prop :=
  p.CallArgs @CensusEncQV2 G

def CA0 (p : Prog) : Prop :=
  CA (fun _ => True) p

theorem of_ca0 {p : Prog} (h : CA0 p) :
    p.CallArgs @CensusEncQV2 (fun _ => True) := h

theorem ca0_of_ca {p : Prog} (h : CA (fun _ => True) p) : CA0 p := h

theorem ca_mono {G G' : Model.Regs → Prop} (hsub : ∀ r, G r → G' r) {p : Prog} (h : CA G' p) :
    CA G p := by
  induction p generalizing G G' with
  | done => exact trivial
  | setRegs g fp k ih =>
    exact ih (fun r ⟨s, hs, hr⟩ => ⟨s, hsub s.regs hs, hr⟩) h
  | bump _ _ ih => exact ih hsub h
  | skip _ _ ih => exact ih hsub h
  | peek f _ ih => exact fun v => ih v (fun r ⟨hr, hf⟩ => ⟨hsub r hr, hf⟩) (h v)
  | choose _ _ _ ih => exact fun v => ih v hsub (h v)
  | test c _ _ iht ihe =>
    exact ⟨iht (fun r ⟨hr, hs⟩ => ⟨hsub r hr, hs⟩) h.1,
           ihe (fun r ⟨hr, hs⟩ => ⟨hsub r hr, hs⟩) h.2⟩
  | call c _ ih =>
    exact ⟨fun s hs => h.1 s (hsub s.regs hs),
           fun v => ih v (fun r ⟨s, t, hs, hrun, hr⟩ => ⟨s, t, hsub s.regs hs, hrun, hr⟩) (h.2 v)⟩
  | raise _ => exact trivial

theorem ca_of_ca0 {G : Model.Regs → Prop} {p : Prog} (h : CA0 p) : CA G p :=
  ca_mono (fun _ _ => trivial) h

/-! ### Unconditional `CensusEncQV2` lemmas for common calls -/

theorem cq_bte (s : State) (pc) :
    CensusEncQV2 s (.exc (.branchTargetException pc)) := ⟨fun _ => Or.inl trivial, trivial⟩
theorem cq_svc (s : State) (imm) :
    CensusEncQV2 s (.exc (.callSupervisor imm)) := ⟨fun _ => Or.inl trivial, trivial⟩
theorem cq_brk (s : State) (imm) :
    CensusEncQV2 s (.exc (.softwareBreakpoint imm)) := ⟨fun _ => Or.inl trivial, trivial⟩
theorem cq_spAlign (s : State) :
    CensusEncQV2 s (.exc .spAlignmentFault) := ⟨fun _ => Or.inl trivial, trivial⟩
theorem cq_undef (s : State) :
    CensusEncQV2 s (.exc .undefinedFault) := ⟨fun _ => Or.inl trivial, trivial⟩
theorem cq_checkSvc (s : State) (imm) :
    CensusEncQV2 s (.exc (.checkSupervisorTrap imm)) := ⟨fun _ => Or.inl trivial, trivial⟩
theorem cq_pac (s : State) (p : PacOp) :
    CensusEncQV2 s (.pac p) := ⟨fun _ => trivial, trivial⟩
theorem cq_barrier (s : State) (b : Model.Barrier) :
    CensusEncQV2 s (.barrier b) := ⟨fun _ => trivial, trivial⟩
theorem cq_barrierExt (s : State) (b : Model.Barrier) :
    CensusEncQV2 s (.barrierExt b) := ⟨fun _ => trivial, trivial⟩
theorem cq_query_triv (s : State) {α : Type} (q : RegQuery α) (hq : q.pre s.regs) :
    CensusEncQV2 s (.query q) := ⟨fun _ _ => hq, trivial⟩
theorem cq_defect (s : State) (d : ModelDefect) :
    CensusEncQV2 s (.defect d) := ⟨fun h => False.elim h, trivial⟩
theorem cq_dcZva (s : State) (a) :
    CensusEncQV2 s (.userSys (.dcZva a)) := ⟨fun _ => trivial, trivial⟩
theorem cq_brbeBranch (s : State) (bt : Model.BranchType) (c : Bool) (pc : BitVec 64) :
    CensusEncQV2 s (.profile (.brbeBranch bt c pc)) := ⟨fun _ => trivial, trivial⟩
theorem cq_speBranch (s : State) (pc : BitVec 64) (bt : Model.BranchType) (c t : Bool) :
    CensusEncQV2 s (.profile (.speBranch pc bt c t)) := ⟨fun _ => trivial, trivial⟩
theorem cq_speOnIsb (s : State) (pc : BitVec 64) :
    CensusEncQV2 s (.profile (.speOnIsb pc)) := ⟨fun _ => trivial, trivial⟩
theorem cq_hint_ne (s : State) (op : Model.SystemHintOp)
    (h1 : op ≠ .SystemHintOp_WFET) (h2 : op ≠ .SystemHintOp_WFIT) :
    CensusEncQV2 s (.userSys (.hint op)) := ⟨fun _ => ⟨h1, h2⟩, trivial⟩
theorem cq_gcsPush (s : State) (a : BitVec 64)
    (h : IsaWitness.Std.Forms.Branch.gcsPushAt s.regs = true) :
    CensusEncQV2 s (.mem (.gcsPush a)) := ⟨fun _ => h, trivial⟩
theorem cq_gcsPop (s : State) (a : BitVec 64) (k : Model.GCSInstruction)
    (h : IsaWitness.Std.Forms.Branch.gcsPushAt s.regs = true) :
    CensusEncQV2 s (.mem (.gcsPop a k)) := ⟨fun _ => h, trivial⟩
theorem cq_haltInstruction (s : State) (h : callHde s.regs = true) :
    CensusEncQV2 s (.debug .haltInstruction) := ⟨fun _ => h, trivial⟩
theorem cq_failDsbTransaction (s : State) (h : callInTransaction s.regs = true) :
    CensusEncQV2 s .failDsbTransaction := ⟨fun _ => h, trivial⟩
theorem cq_speSetDataVA (s : State) (a : BitVec 64)
    (h : Model.Register.SPESampleInFlight.get s.regs = true) :
    CensusEncQV2 s (.profile (.speSetDataVA a)) := ⟨fun _ => h, trivial⟩
theorem cq_speSampleExt (s : State) (ar excl at' : BitVec 1) (isLoad : Bool)
    (h : Model.Register.SPESampleInFlight.get s.regs = true) :
    CensusEncQV2 s (.profile (.speSampleExtendedLoadStore ar excl at' isLoad)) :=
  ⟨fun _ => h, trivial⟩
theorem cq_load64B (s : State) (a acc) (h : featureAt s.regs .FEAT_LS64 = true) :
    CensusEncQV2 s (.mem (.load64B a acc)) := ⟨fun _ => h, trivial⟩
theorem cq_store64B (s : State) (a d acc) (h : featureAt s.regs .FEAT_LS64 = true) :
    CensusEncQV2 s (.mem (.store64B a d acc)) := ⟨fun _ => h, trivial⟩
theorem cq_store64BRet (s : State) (a d acc)
    (h : featureAt s.regs .FEAT_LS64_V = true ∨ featureAt s.regs .FEAT_LS64_ACCDATA = true) :
    CensusEncQV2 s (.mem (.store64BRet a d acc)) := ⟨fun _ => h, trivial⟩
theorem cq_setExclusive (s : State) (a : BitVec 64) (sz : Int)
    (h : sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8 ∨ sz = 16) :
    CensusEncQV2 s (.mem (.setExclusive a sz)) := ⟨fun _ => h, trivial⟩
theorem cq_exclusivePass (s : State) (a : BitVec 64) (sz : Int)
    (h : sz = 1 ∨ sz = 2 ∨ sz = 4 ∨ sz = 8 ∨ sz = 16) :
    CensusEncQV2 s (.mem (.exclusivePass a sz)) := ⟨fun _ => h, trivial⟩

/-! ### Guard-preserving rules for `CA G` -/

theorem of_ca {p : Prog} (h : CA (fun _ => True) p) :
    p.CallArgs @CensusEncQV2 (fun _ => True) := h
theorem ca_done {G : Model.Regs → Prop} : CA G .done := trivial
theorem ca_setRegs {G : Model.Regs → Prop} {g fp} {k : Prog}
    (h : CA (fun r => ∃ s : State, G s.regs ∧ r = g s s.regs) k) : CA G (.setRegs g fp k) := h
theorem ca_bump {G : Model.Regs → Prop} {site} {k : Prog} (h : CA G k) : CA G (.bump site k) := h
theorem ca_skip {G : Model.Regs → Prop} {ks} {k : Prog} (h : CA G k) : CA G (.skip ks k) := h
theorem ca_peek {G : Model.Regs → Prop} {α : Type} {f : Model.Regs → α} {k : α → Prog}
    (h : ∀ v, CA G (k v)) : CA G (.peek f k) := fun v => ca_mono (fun _ hr => hr.1) (h v)
theorem ca_peek_guard {G : Model.Regs → Prop} {α : Type} {f : Model.Regs → α} {k : α → Prog}
    (h : ∀ v, CA (fun r => G r ∧ f r = v) (k v)) : CA G (.peek f k) := h
theorem ca_choose {G : Model.Regs → Prop} {α : Type} {site} {u : Undef α} {k : α → Prog}
    (h : ∀ v, CA G (k v)) : CA G (.choose site u k) := h
theorem ca_test_regs {G : Model.Regs → Prop} {c : Model.Regs → Bool} {t e : Prog}
    (ht : CA (fun r => G r ∧ c r = true) t)
    (he : CA (fun r => G r ∧ c r = false) e) :
    CA G (.test (fun s => c s.regs) t e) :=
  ⟨ca_mono (fun r ⟨hg, s, hs, hc⟩ => ⟨hg, by simpa [hs] using hc⟩) ht,
   ca_mono (fun r ⟨hg, s, hs, hc⟩ => ⟨hg, by simpa [hs] using hc⟩) he⟩
theorem ca_test {G : Model.Regs → Prop} {c} {t e : Prog}
    (ht : CA (fun r => G r ∧ ∃ s : State, s.regs = r ∧ c s = true) t)
    (he : CA (fun r => G r ∧ ∃ s : State, s.regs = r ∧ c s = false) e) :
    CA G (.test c t e) := ⟨ht, he⟩
theorem ca_call {G : Model.Regs → Prop} {α : Type} {c : State → Call α} {k : α → Prog}
    (hc : ∀ s, G s.regs → CensusEncQV2 s (c s))
    (h : ∀ v, CA (fun r => ∃ s t, G s.regs ∧ (c s).run s = .ok v t ∧ t.regs = r) (k v)) :
    CA G (.call c k) := ⟨hc, h⟩
theorem ca_raise {G : Model.Regs → Prop} {e} : CA G (.raise e) := trivial

/-! ### One lemma per `Prog` constructor (at `CA0`) -/

theorem done : CA0 .done := trivial
theorem setRegs {g fp} {k : Prog} (h : CA0 k) : CA0 (.setRegs g fp k) := by
  change CA _ k; exact ca_of_ca0 h
theorem bump {site} {k : Prog} (h : CA0 k) : CA0 (.bump site k) := h
theorem skip {ks} {k : Prog} (h : CA0 k) : CA0 (.skip ks k) := h
theorem peek {α : Type} {f : Model.Regs → α} {k : α → Prog} (h : ∀ v, CA0 (k v)) :
    CA0 (.peek f k) := fun v => ca_of_ca0 (h v)
theorem choose {α : Type} {site} {u : Undef α} {k : α → Prog} (h : ∀ v, CA0 (k v)) :
    CA0 (.choose site u k) := fun v => h v
theorem test {c} {t e : Prog} (ht : CA0 t) (he : CA0 e) : CA0 (.test c t e) :=
  ⟨ca_of_ca0 ht, ca_of_ca0 he⟩
theorem call {α : Type} {c : State → Call α} {k : α → Prog}
    (hc : ∀ s, CensusEncQV2 s (c s)) (h : ∀ v, CA0 (k v)) : CA0 (.call c k) :=
  ⟨fun s _ => hc s, fun v => ca_of_ca0 (h v)⟩
theorem raise {e} : CA0 (.raise e) := trivial

theorem closed : Impl.SimdControlFacts.ControlClosed CA0 :=
  ⟨fun ht he => test ht he, fun h => bump h⟩

/-! ### Guarded helpers for `SimdAccess` EL2/EL3 traps -/

theorem testRegs_guard {G : Model.Regs → Prop} {c : Model.Regs → Bool} {t e : Prog}
    (ht : CA (fun r => G r ∧ c r = true) t)
    (he : CA (fun r => G r ∧ c r = false) e) : CA G (Impl.SimdAccess.testRegs c t e) :=
  ⟨ca_mono (fun r ⟨hg, s, hs, hc⟩ => ⟨hg, by simpa [hs] using hc⟩) ht,
   ca_mono (fun r ⟨hg, s, hs, hc⟩ => ⟨hg, by simpa [hs] using hc⟩) he⟩

theorem test_guard {G : Model.Regs → Prop} {c : State → Bool} {t e : Prog}
    (ht : CA G t) (he : CA G e) : CA G (.test c t e) :=
  ⟨ca_mono (fun _ h => h.1) ht, ca_mono (fun _ h => h.1) he⟩

theorem call_guard {G : Model.Regs → Prop} {α : Type} {c : State → Call α} {k : α → Prog}
    (hc : ∀ s, G s.regs → CensusEncQV2 s (c s)) (h : ∀ v, CA0 (k v)) : CA G (.call c k) :=
  ⟨hc, fun v => ca_of_ca0 (h v)⟩

theorem bumps_ca {G : Model.Regs → Prop} (sites : List Nat) {p : Prog} (h : CA G p) :
    CA G (sites.foldr Prog.bump p) := by
  induction sites with
  | nil => exact h
  | cons _ _ ih => exact ih

theorem askEL2_guard {G : Model.Regs → Prop} {k : Bool → Prog}
    (ht : CA (fun r => G r ∧ Std.SimdAccess.el2At r = true) (k true))
    (hf : CA G (k false)) : CA G (Impl.SimdAccess.askEL2 k) := by
  unfold Impl.SimdAccess.askEL2
  refine testRegs_guard ?_ (ca_mono (fun _ h => h.1) hf)
  refine testRegs_guard ?_ (ca_mono (fun r ⟨⟨hg, h2⟩, h3⟩ => ⟨hg, by
    change (Impl.SimdAccess.hasEL2 r && (!Impl.SimdAccess.hasEL3 r || Impl.SimdAccess.nonSecure r ||
      (Impl.SimdAccess.secureEL2 r && Impl.SimdAccess.secureEL2Allowed r))) = true
    simp [h2, h3]⟩) ht)
  refine testRegs_guard (ca_mono (fun r ⟨⟨⟨hg, h2⟩, _⟩, hns⟩ => ⟨hg, by
    change (Impl.SimdAccess.hasEL2 r && (!Impl.SimdAccess.hasEL3 r || Impl.SimdAccess.nonSecure r ||
      (Impl.SimdAccess.secureEL2 r && Impl.SimdAccess.secureEL2Allowed r))) = true
    simp [h2, hns]⟩) ht) ?_
  refine testRegs_guard ?_ (ca_mono (fun _ h => h.1.1.1.1) hf)
  refine bumps_ca _ (testRegs_guard (ca_mono (fun r ⟨⟨⟨⟨⟨hg, h2⟩, _⟩, _⟩, hs2⟩, hsa⟩ => ⟨hg, by
    change (Impl.SimdAccess.hasEL2 r && (!Impl.SimdAccess.hasEL3 r || Impl.SimdAccess.nonSecure r ||
      (Impl.SimdAccess.secureEL2 r && Impl.SimdAccess.secureEL2Allowed r))) = true
    simp [h2, hs2, hsa]⟩) ht) (ca_mono (fun _ h => h.1.1.1.1.1) hf))

theorem askEL2_guard0 {k : Bool → Prog}
    (ht : CA (fun r => True ∧ Std.SimdAccess.el2At r = true) (k true))
    (hf : CA0 (k false)) : CA0 (Impl.SimdAccess.askEL2 k) :=
  askEL2_guard ht hf

theorem fpTrap_el1 : CA0 (Impl.SimdAccess.fpTrap Model.EL1) :=
  call (fun _ => ⟨fun _ => Or.inl (Or.inl rfl), trivial⟩) (fun _ => done)

theorem fpTrap_el2 {G : Model.Regs → Prop} (h : ∀ r, G r → Std.SimdAccess.el2At r = true) :
    CA G (Impl.SimdAccess.fpTrap Model.EL2) :=
  ⟨fun s hs => ⟨fun _ => Or.inl (Or.inr ⟨rfl, h s.regs hs⟩), trivial⟩, fun _ => trivial⟩

theorem fpTrap_el3 {G : Model.Regs → Prop}
    (h : ∀ r, G r → (Std.SimdAccess.hasEL3 r && Std.SimdAccess.el3TrapEnabled r) = true) :
    CA G (Impl.SimdAccess.fpTrap Model.EL3) :=
  ⟨fun s hs => ⟨fun _ => Or.inr (Or.inl ⟨rfl, h s.regs hs⟩), trivial⟩, fun _ => trivial⟩

theorem checkEL3 {p : Prog} (h : CA0 p) : CA0 (Impl.SimdAccess.checkEL3 p) := by
  unfold Impl.SimdAccess.checkEL3
  refine testRegs_guard ?_ (ca_of_ca0 h)
  refine testRegs_guard trivial ?_
  exact fpTrap_el3 (fun r hr => hr.1.2)

theorem checkCptr {p : Prog} (h : CA0 p) : CA0 (Impl.SimdAccess.checkCptr p) := by
  unfold Impl.SimdAccess.checkCptr
  refine askEL2_guard ?_ (ca_of_ca0 (checkEL3 h))
  unfold Impl.SimdAccess.afterEL2Query
  simp only [↓reduceIte]
  refine testRegs_guard ?_ ?_
  · exact testRegs_guard (fpTrap_el2 (fun _ hr => hr.1.1.2)) (ca_of_ca0 (checkEL3 h))
  · exact testRegs_guard (fpTrap_el2 (fun _ hr => hr.1.1.2)) (ca_of_ca0 (checkEL3 h))

theorem checkFpen {p : Prog} (h : CA0 p) : CA0 (Impl.SimdAccess.checkFpen p) := by
  unfold Impl.SimdAccess.checkFpen
  refine Impl.SimdControlFacts.askHost closed (fun host => ?_)
  cases host
  · exact bump (test fpTrap_el1 (checkCptr h))
  · exact checkCptr h

theorem smTrap_ok (seed : Model.ExceptionRecord) (sp : Model.PASpace) (pa : BitVec 56) :
    EntryLivenessKindExt (Impl.SimdAccess.smTrapRecord seed sp pa).exceptype ∧
    (Impl.SimdAccess.smTrapRecord seed sp pa).pavalid = false ∧
    Exception.reportsFar (Impl.SimdAccess.smTrapRecord seed sp pa).exceptype = false ∧
    (ExceptionClass.ofException
      (Impl.SimdAccess.smTrapRecord seed sp pa).exceptype).writesFar = false := by
  unfold Impl.SimdAccess.smTrapRecord
  dsimp only
  refine ⟨Or.inr (Or.inr (Or.inl rfl)), rfl, by decide, by decide⟩

theorem enterStreaming_el1 : CA0 (Impl.SimdAccess.enterStreamingTrap Model.EL1) := by
  unfold Impl.SimdAccess.enterStreamingTrap
  refine choose fun seed => choose fun sp => choose fun pa =>
    call (fun _ => ⟨fun _ => Or.inl ⟨Or.inl rfl, smTrap_ok seed sp pa⟩, trivial⟩) (fun _ => done)

theorem enterStreaming_el2 {G : Model.Regs → Prop}
    (h : ∀ r, G r → Std.SimdAccess.el2At r = true) :
    CA G (Impl.SimdAccess.enterStreamingTrap Model.EL2) := by
  unfold Impl.SimdAccess.enterStreamingTrap
  refine fun seed sp pa =>
    ⟨fun s hs => ⟨fun _ => Or.inl ⟨Or.inr ⟨rfl, h s.regs hs⟩, smTrap_ok seed sp pa⟩, trivial⟩,
     fun _ => trivial⟩

theorem streamingTrap : CA0 Impl.SimdAccess.streamingTrap := by
  unfold Impl.SimdAccess.streamingTrap
  refine askEL2_guard ?_ (ca_of_ca0 enterStreaming_el1)
  simp only [↓reduceIte]
  exact testRegs_guard (enterStreaming_el2 (fun _ hr => hr.1.2)) (ca_of_ca0 enterStreaming_el1)

theorem checkStreaming {p : Prog} (h : CA0 p) : CA0 (Impl.SimdAccess.checkStreaming p) :=
  IsaWitness.Forms.Kit.Raises.Facts.checkStreaming closed h streamingTrap

theorem checkAdvSimd {p : Prog} (h : CA0 p) : CA0 (Impl.SimdAccess.checkAdvSimd p) :=
  checkFpen (checkStreaming h)

/-! ### Remaining kit control heads -/

theorem askEL2 {k : Bool → Prog} (h : ∀ b, CA0 (k b)) : CA0 (Impl.SimdAccess.askEL2 k) :=
  Impl.SimdControlFacts.askEL2 closed h
theorem askHost {k : Bool → Prog} (h : ∀ b, CA0 (k b)) : CA0 (Impl.SimdAccess.askHost k) :=
  Impl.SimdControlFacts.askHost closed h
theorem askFullA64 {k : Bool → Prog} (h : ∀ b, CA0 (k b)) : CA0 (Impl.SimdAccess.askFullA64 k) :=
  Impl.SimdControlFacts.askFullA64 closed h
theorem askEL0Mode {k : Bool → Prog} (h : ∀ b, CA0 (k b)) :
    CA0 (Impl.VectorEnable.askEL0Mode k) :=
  Impl.SimdControlFacts.askEL0Mode closed h
theorem queryMode (stream : Bool) {k : Bool → Prog} (h : ∀ b, CA0 (k b)) :
    CA0 (Impl.VectorEnable.queryMode stream k) :=
  Impl.SimdControlFacts.queryMode closed stream h
theorem askEnabled {k : Bool → Prog} (h : ∀ b, CA0 (k b)) :
    CA0 (Impl.VectorEnable.askEnabled k) :=
  Impl.SimdControlFacts.askEnabled closed h
theorem lengthSetup (stream : Bool) {p : Prog} (h : CA0 p) :
    CA0 (Impl.SimdLength.lengthSetup stream p) :=
  Impl.SimdControlFacts.lengthSetup closed stream h
theorem undef : CA0 (Prog.raise (fun _ => .Error_Undefined ())) := trivial
theorem bumps (sites : List Nat) {p : Prog} (h : CA0 p) : CA0 (sites.foldr Prog.bump p) :=
  closed.bumps sites h

theorem eodW {p : Prog} (bti : Bool) (h : CA0 p) : CA0 (Impl.EodCases.eodW bti p) := by
  cases bti
  · exact h
  · exact test (call (fun _ => ⟨fun _ => Or.inl trivial, trivial⟩) fun _ => h) h

theorem cuStep (site : Nat) (overlap bti : Bool) (k : Bool → Prog) (h : ∀ b, CA0 (k b)) :
    CA0 (Impl.LdstKit.ExclStoreCU.cuStep site overlap bti k) := by
  cases overlap
  · exact h false
  · unfold Impl.LdstKit.ExclStoreCU.cuStep
    refine choose fun rank => ?_
    cases Impl.LdstKit.pairAction rank <;> first | exact h _ | exact eodW bti raise

theorem rangeProgram {α : Type} (count : Nat) (step : Nat → α → (α → Prog) → Prog) (accum : α)
    (next : α → Prog) (each : ∀ i a k, (∀ v, CA0 (k v)) → CA0 (step i a k))
    (finish : ∀ a, CA0 (next a)) : CA0 (Impl.RangeTransfer.program count step accum next) :=
  Impl.RangeTransfer.program_property CA0 count step accum next each finish

theorem thenProg {p q : Prog} (hp : CA0 p) (hq : CA0 q) : CA0 (Impl.Prog.thenProg p q) := by
  have aux : ∀ (p : Prog) G, p.CallArgs @CensusEncQV2 G →
      (Impl.Prog.thenProg p q).CallArgs @CensusEncQV2 G := by
    intro p
    induction p with
    | done => intro G _; exact ca_of_ca0 hq
    | setRegs _ _ _ ih => intro G h; exact ih _ h
    | bump _ _ ih => intro G h; exact ih _ h
    | skip _ _ ih => intro G h; exact ih _ h
    | peek _ _ ih => intro G h v; exact ih v _ (h v)
    | choose _ _ _ ih => intro G h v; exact ih v _ (h v)
    | test _ _ _ iht ihe => intro G h; exact ⟨iht _ h.1, ihe _ h.2⟩
    | call _ _ ih => intro G h; exact ⟨h.1, fun v => ih v _ (h.2 v)⟩
    | raise _ => intro G _; exact trivial
  exact aux p (fun _ => True) hp

/-! ### Generic D906 theorem: unconditional-call forms need zero per-form walking -/

def UncondCallKind : CallKind → Bool
  | .callSupervisor | .softwareBreakpoint | .spAlignmentFault | .branchTargetException
  | .undefinedFault | .checkSupervisorTrap | .barrier | .barrierExt | .pac
  | .defect _ => true
  | _ => false

theorem cq_of_uncondCallKind (s : State) {α : Type} (c : Call α)
    (h : UncondCallKind c.kind = true) : CensusEncQV2 s c := by
  cases c with
  | mem m => cases m <;> cases h
  | exc e =>
    cases e with
    | callSupervisor _ => exact cq_svc s _
    | softwareBreakpoint _ => exact cq_brk s _
    | spAlignmentFault => exact cq_spAlign s
    | branchTargetException _ => exact cq_bte s _
    | undefinedFault => exact cq_undef s
    | checkSupervisorTrap _ => exact cq_checkSvc s _
    | systemAccessTrap _ _ | fpAccessTrap _ | takeException _ _ _ _ | alignmentAbort _ _ =>
      cases h
  | barrier _ => exact cq_barrier s _
  | barrierExt _ => exact cq_barrierExt s _
  | sys op => cases op <;> cases h
  | userSys op => cases op <;> cases h
  | profile _ => cases h
  | debug _ => cases h
  | failDsbTransaction => cases h
  | pac _ => exact cq_pac s _
  | query _ => cases h
  | defect _ => exact cq_defect s _

theorem callArgs_of_calls_prog {p : Prog} {ks : List CallKind} (hc : p.Calls ks)
    (hu : ks.all UncondCallKind = true) : p.CallArgs @CensusEncQV2 (fun _ => True) := by
  have hmem : ∀ k ∈ ks, UncondCallKind k = true := fun k hk => List.all_eq_true.mp hu k hk
  have aux : ∀ {p : Prog} (G : Model.Regs → Prop), p.Calls ks → p.CallArgs @CensusEncQV2 G := by
    intro p G hc
    induction hc generalizing G with
    | done => exact trivial
    | setRegs _ ih => exact ih _
    | bump _ ih => exact ih _
    | skip _ ih => exact ih _
    | peek _ ih => exact fun v => ih v _
    | choose _ ih => exact fun v => ih v _
    | test _ _ iht ihe => exact ⟨iht _, ihe _⟩
    | call hck _ ih =>
      exact ⟨fun s _ => cq_of_uncondCallKind s _ (hmem _ (hck s)), fun v => ih v _⟩
    | raise => exact trivial
  exact aux (fun _ => True) hc

theorem callArgs_of_calls {f : Form} (d : FormData f)
    (hc : d.AllProgs (·.Calls d.calls)) (hu : d.calls.all UncondCallKind = true) :
    d.AllProgs (·.CallArgs @CensusEncQV2 (fun _ => True)) :=
  fun cs hcs real _ x => callArgs_of_calls_prog (hc cs hcs real x) hu

end
end IsaWitness.Forms.Kit.CallArgs.Rules
