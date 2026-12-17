/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.OccPair
public import IsaWitness.ModelIface.Step.Agreement.Internal.PollPubAgreement
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.CycleReads
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL
open IsaWitness.Std.UserView.PollPub

/-!
# `ModelIface.Step.TwoRun.TpiPoll`: the interrupt poll's choice trace is independent of the pending
and mask data (G4 TPI)

`CPair` (`TwoRun.OccPair`) walks of the poll callees. A value from a register outside `V`
(`__GIC_Pending` through the pending sources, the `PSTATE` masks) is carried as unrelated data;
every draw and every branch that guards a draw is matched across the runs from `pollPubReads`
(`PollPubAgreement`), `PSTATE.EL`/`nRW` and the shared draws. `cpair_walk` closes a goal only by
the `OccPair` lemmas; a data-dependent branch is accepted only through `cpair_ite_any`, whose four
pairings must each close (in practice: branches that only read registers).
-/

@[expose] public section
namespace IsaWitness.ModelIface.Step.TwoRun.TpiPoll
variable [IsaWitness.ModelIface.Step.StepFacts]
set_option maxHeartbeats 3500000
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 24000

private theorem query_writeReg {α : Type} (r : RegisterRef Regs α) (v : α) :
    RegisterQuery (writeReg r v) := by
  refine (registerQuery_iff _).2 fun s t h => ?_
  have hr : s.regs = t.regs := congrArg Prod.fst h
  have hcs : s.choiceState = t.choiceState := congrArg (fun x => x.2.1) h
  have hocc : s.choiceOcc = t.choiceOcc := congrArg (fun x => x.2.2) h
  simp only [PreSail.writeReg_apply, queryResult, queryInputs, hr, hcs, hocc]

private theorem query_feature (f : Feature) : RegisterQuery (IsFeatureImplemented f) := by
  refine (registerQuery_iff _).2 fun s t h => ?_
  have hr : s.regs = t.regs := congrArg Prod.fst h
  simp only [Exception.isFeatureImplemented_run, queryResult, h, hr]

local macro "q_step" : tactic =>
  `(tactic| repeat' (first
    | rl_heads queryClosed resolving (intros; subst_vars; rfl)
    | (apply query_writeReg)
    | (apply query_feature)
    | ev_known_inst IsaWitness.Std.UserView.CycleReads.QueryAuto
    | ev_known_inst IsaWitness.ModelIface.Step.TwoRun.QAuto
    | rl_prims queryClosed resolving (intros; subst_vars; rfl)
    | ev_unfold_head
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])))

variable {V : List Loc}

theorem cpair_bind_q {α γ δ : Type} {R : γ → δ → Prop} {p : SailM α} {f : α → SailM γ}
    {g : α → SailM δ} (hV : ∀ l ∈ pollPubReads, l ∈ V) (hq : RegisterQuery p)
    (ha : ActionRequires pollPubReads p) (hk : ∀ a, CPair V R (f a) (g a)) :
    CPair V R (p >>= f) (p >>= g) :=
  cpair_bind (cpair_of_query_requires hq ha hV) (fun a b h => h ▸ hk a)

omit [IsaWitness.ModelIface.Step.StepFacts] in
theorem cpair_bind_eq {α γ δ : Type} {R : γ → δ → Prop} {p q : SailM α} {f : α → SailM γ}
    {g : α → SailM δ} (hp : CPair V Eq p q) (hk : ∀ a, CPair V R (f a) (g a)) :
    CPair V R (p >>= f) (q >>= g) :=
  cpair_bind hp (fun a b h => h ▸ hk a)

/-- A pub-only register query: equal values from `V`-agreement. -/
def PubQ {α : Type} (p : SailM α) : Prop := RegisterQuery p ∧ ActionRequires pollPubReads p

theorem cpair_bind_pq {α γ δ : Type} {R : γ → δ → Prop} {p : SailM α} {f : α → SailM γ}
    {g : α → SailM δ} (hV : ∀ l ∈ pollPubReads, l ∈ V) (h : PubQ p)
    (hk : ∀ a, CPair V R (f a) (g a)) : CPair V R (p >>= f) (p >>= g) :=
  cpair_bind_q hV h.1 h.2 hk

theorem pq_EL2Enabled : PubQ (EL2Enabled ()) :=
  ⟨by unfold EL2Enabled; q_step, of_spe (SpeQuery.SpeAuto.ArmFull.Functions.EL2Enabled ())⟩
theorem pq_HaveFeatNMI : PubQ (HaveFeatNMI ()) :=
  ⟨by unfold HaveFeatNMI; q_step, PollAuto.ArmFull.Functions.HaveFeatNMI ()⟩
theorem pq_SCTLR_read__1 : PubQ (SCTLR_read__1 ()) :=
  ⟨by unfold SCTLR_read__1; q_step, PollAuto.ArmFull.Functions.SCTLR_read__1 ()⟩
theorem pq_IsHCRXEL2Enabled : PubQ (IsHCRXEL2Enabled ()) :=
  ⟨by unfold IsHCRXEL2Enabled; q_step, PollAuto.ArmFull.Functions.IsHCRXEL2Enabled ()⟩

theorem pq_HaveVirtHostExt : PubQ (HaveVirtHostExt ()) :=
  ⟨by unfold HaveVirtHostExt; q_step,
    of_spe (SpeQuery.SpeAuto.ArmFull.Functions.HaveVirtHostExt ())⟩
theorem pq_ELUsingAArch32 (el : BitVec 2) : PubQ (ELUsingAArch32 el) :=
  ⟨by unfold ELUsingAArch32; q_step, of_spe (SpeQuery.SpeAuto.ArmFull.Functions.ELUsingAArch32 el)⟩
theorem pq_HaveEL (el : BitVec 2) : PubQ (HaveEL el) :=
  ⟨by unfold HaveEL; q_step, of_spe (SpeQuery.SpeAuto.ArmFull.Functions.HaveEL el)⟩

omit [IsaWitness.ModelIface.Step.StepFacts] in
/-- `IRQPending` reads `__GIC_Pending` and nothing else: a data leaf. -/
theorem keep_IRQPending : Keep (IRQPending ()) := by
  unfold IRQPending __GIC_InterruptPending
  exact keep_bind (keep_bind (keep_readReg _) (fun _ => keep_pure _)) (fun _ => keep_pure _)

omit [IsaWitness.ModelIface.Step.StepFacts] in
theorem cpair_bind_rdpub {α γ δ : Type} {R : γ → δ → Prop} (r : RegisterRef Regs α)
    {f : α → SailM γ} {g : α → SailM δ} (h : ∀ a b, Agree V a b → r.get a = r.get b)
    (hk : ∀ x, CPair V R (f x) (g x)) : CPair V R (readReg r >>= f) (readReg r >>= g) :=
  cpair_bind (cpair_readReg r h) (fun a b e => e ▸ hk a)

syntax "cpair_walk " term:max term:max term:max : tactic

local macro "keep_step" : tactic => `(tactic| repeat' (first
  | (apply keep_pure)
  | (apply keep_readReg)
  | (apply keep_bind <;> intros)
  | (apply keep_ite)
  | (dsimp only)))

macro_rules
  | `(tactic| cpair_walk $hV $hel $hnrw) => `(tactic| repeat' (first
    | (simp only [bind_assoc])
    | (simp only [↓reduceIte, Bool.false_eq_true, ite_true, ite_false, if_true, if_false])
    | (simp only [undefined_bitvector_at, undefined_bool_at, PreSail.undefined_bitvector_at,
        PreSail.undefined_bool_at, pure_bind])
    | (refine cpair_bind (cpair_occLabel _) (fun a b h => ?_); subst h)
    | (apply cpair_bind_chooseAt; intro a)
    | (refine cpair_bind_pq $hV pq_EL2Enabled (fun a => ?_))
    | (refine cpair_bind_pq $hV pq_HaveFeatNMI (fun a => ?_))
    | (refine cpair_bind_pq $hV pq_SCTLR_read__1 (fun a => ?_))
    | (refine cpair_bind_pq $hV pq_IsHCRXEL2Enabled (fun a => ?_))
    | (refine cpair_bind_pq $hV pq_HaveVirtHostExt (fun a => ?_))
    | (refine cpair_bind_pq $hV (pq_ELUsingAArch32 _) (fun a => ?_))
    | (refine cpair_bind_pq $hV (pq_HaveEL _) (fun a => ?_))
    | (refine cpair_bind (R₁ := fun _ _ => True) (cpair_of_keep2 keep_IRQPending keep_IRQPending)
        (fun a b _ => ?_))
    | (refine cpair_bind (cpair_readPstate $hel $hnrw) (fun a b h => ?_)
       obtain ⟨he, hn⟩ := h
       try simp only [he, hn])
    | (refine cpair_bind_rdpub _ ?h (fun a => ?_)
       case h => (intro a b ha; first
         | exact agree_b64 ha .HCR_EL2 ($hV _ (by decide))
         | exact agree_b64 ha .HCRX_EL2 ($hV _ (by decide))
         | exact agree_b64 ha .SCR_EL3 ($hV _ (by decide))))
    | (refine cpair_bind (R₁ := fun _ _ => True) (cpair_readReg _ (fun _ _ _ => trivial))
        (fun a b _ => ?_))
    | (refine cpair_bind (R₁ := fun _ _ => True) (cpair_readReg _ (fun _ _ _ => trivial))
        (fun a b _ => ?_))
    | (apply cpair_ite)
    | (exact cpair_pure _ _ trivial)
    | (exact cpair_pure _ _ rfl)
    | (apply cpair_of_keep2 <;> (keep_step; done))
    | (refine cpair_bind_eq ?h (fun a => ?_)
       case h => (cpair_walk $hV $hel $hnrw; done))
    | (refine cpair_bind (R₁ := fun _ _ => True) ?_ (fun a b _ => ?_))
    | (apply cpair_ite_any)
    | (dsimp only)))

/-- **Virtual**: two runs of `AArch64_PendingUnmaskedVirtualInterrupts` with any masks, from
states agreeing on `V ⊇ pollPubReads ∪ {EL, nRW}` with equal choice inputs, end agreeing on `V`
with equal `choiceState` and `choiceOcc` (values unrelated). -/
theorem virt_cpair (hV : ∀ l ∈ pollPubReads, l ∈ V) (hel : Loc.pstate .EL ∈ V)
    (hnrw : Loc.pstate .nRW ∈ V)
    (m₁ m₂ : BitVec 3) :
    CPair V (fun _ _ => True) (AArch64_PendingUnmaskedVirtualInterrupts m₁)
      (AArch64_PendingUnmaskedVirtualInterrupts m₂) := by
  unfold AArch64_PendingUnmaskedVirtualInterrupts
  cpair_walk hV hel hnrw
/-- **Physical**: as `virt_cpair`, for `AArch64_PendingUnmaskedPhysicalInterrupts`. The pending
sources (`__GIC_Pending` via `IRQPending`, the pure FIQ/SError sources) and the masks are data. -/
theorem phys_cpair (hV : ∀ l ∈ pollPubReads, l ∈ V) (hel : Loc.pstate .EL ∈ V)
    (hnrw : Loc.pstate .nRW ∈ V) (m₁ m₂ : BitVec 3) :
    CPair V (fun _ _ => True) (AArch64_PendingUnmaskedPhysicalInterrupts m₁)
      (AArch64_PendingUnmaskedPhysicalInterrupts m₂) := by
  unfold AArch64_PendingUnmaskedPhysicalInterrupts
  cpair_walk hV hel hnrw

/-! ## The poll and `TakePendingInterrupts` returning `false` -/

/-- (Copy of the private `TwoRun.CycleChoice` prefix.) Prefix of `TakePendingInterrupts req` at
EL0 AArch64 up to the pending-interrupt check. -/
noncomputable def tpiPoll64 (req : InterruptReq) :
    SailM (Bool × Bool × Bool × Bool × Bool × Bool) := do
  let _ ← (do let l ← occLabel 2871; undefined_bool_at l ())
  let _ ← (do let l ← occLabel 2872; undefined_bool_at l ())
  let _ ← (do let l ← occLabel 2873; undefined_bool_at l ())
  let _ ← (do let l ← occLabel 2874; undefined_bool_at l ())
  let _ ← (do let l ← occLabel 2875; undefined_bool_at l ())
  let _ ← (do let l ← occLabel 2876; undefined_bool_at l ())
  let _ ← (do let l ← occLabel 2877; undefined_bool_at l ())
  let _ ← (do let l ← occLabel 2878; undefined_bool_at l ())
  let _ ← (do let l ← occLabel 2879; undefined_bool_at l ())
  let _ ← (do let l ← occLabel 2880; undefined_bool_at l ())
  let _ ← UsingAArch32 ()
  let w__3 ← readReg Register.PSTATE
  let w__4 ← readReg Register.PSTATE
  let w__5 ← readReg Register.PSTATE
  let (vSE, vIRQ, vFIQ) ← AArch64_PendingUnmaskedVirtualInterrupts (w__3.A +++ (w__4.I +++ w__5.F))
  let w__7 ← readReg Register.PSTATE
  let w__8 ← readReg Register.PSTATE
  let w__9 ← readReg Register.PSTATE
  let (SE, IRQ, FIQ) ← AArch64_PendingUnmaskedPhysicalInterrupts (w__7.A +++ (w__8.I +++ w__9.F))
  let SE := if !req.take_SE then false else SE
  let vSE := if !req.take_vSE then false else vSE
  let IRQ := if !req.take_IRQ then false else IRQ
  let vIRQ := if !req.take_vIRQ then false else vIRQ
  let FIQ := if !req.take_FIQ then false else FIQ
  let vFIQ := if !req.take_vFIQ then false else vFIQ
  pure (FIQ, IRQ, SE, vFIQ, vIRQ, vSE)

omit [IsaWitness.ModelIface.Step.StepFacts] in
private theorem undefBool_regs (site : Nat) (s : State) :
    ∃ b u, (do let l ← occLabel site; undefined_bool_at l ()) s = .ok b u ∧ u.regs = s.regs := by
  have h1 : (occLabel site : SailM ChoiceLabel) s = .ok (nextLabel site s) (bumpState site s) := by
    simp [occLabel, PreSail.occLabel, nextLabel, bumpState, MonadStateOf.modifyGet, modifyGet,
      EStateM.modifyGet]
  have h2 : (do let l ← occLabel site; undefined_bool_at l ()) s =
      .ok (oracleChoiceSource.chooseAt .bool (nextLabel site s) (bumpState site s).choiceState)
        (bumpState site s) := by
    simp only [bind, EStateM.bind, h1, undefined_bool_at, PreSail.undefined_bool_at,
      PreSail.chooseAt, pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get]
  exact ⟨_, bumpState site s, h2, rfl⟩

omit [IsaWitness.ModelIface.Step.StepFacts] in
private theorem bind_okS {α β : Type} {m : SailM α} {k : α → SailM β} {s u : State} {a : α}
    (h : m s = .ok a u) : (m >>= k) s = k a u := by
  simp only [bind, EStateM.bind, h]

theorem tpi_false_eq_poll64 (req : InterruptReq) {s t : State}
    (hu : Debug.UserCtx s)
    (h : TakePendingInterrupts req s = .ok false t) :
    tpiPoll64 req s = .ok (false, false, false, false, false, false) t := by
  obtain ⟨b0, s0, h0, r0⟩ := undefBool_regs 2871 s
  obtain ⟨b1, s1, h1, r1⟩ := undefBool_regs 2872 s0
  obtain ⟨b2, s2, h2, r2⟩ := undefBool_regs 2873 s1
  obtain ⟨b3, s3, h3, r3⟩ := undefBool_regs 2874 s2
  obtain ⟨b4, s4, h4, r4⟩ := undefBool_regs 2875 s3
  obtain ⟨b5, s5, h5, r5⟩ := undefBool_regs 2876 s4
  obtain ⟨b6, s6, h6, r6⟩ := undefBool_regs 2877 s5
  obtain ⟨b7, s7, h7, r7⟩ := undefBool_regs 2878 s6
  obtain ⟨b8, s8, h8, r8⟩ := undefBool_regs 2879 s7
  obtain ⟨b9, s9, h9, r9⟩ := undefBool_regs 2880 s8
  have hr9 : s9.regs = s.regs :=
    r9.trans (r8.trans (r7.trans (r6.trans (r5.trans
      (r4.trans (r3.trans (r2.trans (r1.trans r0))))))))
  have hua32 : UsingAArch32 () s9 = .ok false s9 :=
    Exception.usingAArch32_false s9 (hr9 ▸ hu.aarch64) (by simp [hr9, hu.aa64el0])
  unfold TakePendingInterrupts at h
  unfold tpiPoll64
  rw [bind_okS h0, bind_okS h1, bind_okS h2, bind_okS h3, bind_okS h4,
      bind_okS h5, bind_okS h6, bind_okS h7, bind_okS h8, bind_okS h9, bind_okS hua32] at h ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
  have hrp : ∀ u : State, (readReg Register.PSTATE : SailM ProcState) u = .ok u.regs.PSTATE u :=
    fun _ => rfl
  rw [bind_okS (hrp s9), bind_okS (hrp s9), bind_okS (hrp s9)] at h ⊢
  cases hv : AArch64_PendingUnmaskedVirtualInterrupts
      (s9.regs.PSTATE.A +++ (s9.regs.PSTATE.I +++ s9.regs.PSTATE.F)) s9 with
  | error e u => simp only [bind, EStateM.bind, hv] at h; cases h
  | ok vres sv =>
    rw [bind_okS hv] at h ⊢
    rcases vres with ⟨vSE, vIRQ, vFIQ⟩
    rw [bind_okS (hrp sv), bind_okS (hrp sv), bind_okS (hrp sv)] at h ⊢
    cases hp : AArch64_PendingUnmaskedPhysicalInterrupts
        (sv.regs.PSTATE.A +++ (sv.regs.PSTATE.I +++ sv.regs.PSTATE.F)) sv with
    | error e u => simp only [bind, EStateM.bind, hp] at h; cases h
    | ok pres sp =>
      rw [bind_okS hp] at h ⊢
      rcases pres with ⟨SE, IRQ, FIQ⟩
      dsimp only at h ⊢
      generalize (if (!req.take_SE) = true then false else SE) = SE' at h ⊢
      generalize (if (!req.take_vSE) = true then false else vSE) = vSE' at h ⊢
      generalize (if (!req.take_IRQ) = true then false else IRQ) = IRQ' at h ⊢
      generalize (if (!req.take_vIRQ) = true then false else vIRQ) = vIRQ' at h ⊢
      generalize (if (!req.take_FIQ) = true then false else FIQ) = FIQ' at h ⊢
      generalize (if (!req.take_vFIQ) = true then false else vFIQ) = vFIQ' at h ⊢
      cases hpend : (((((SE' || FIQ') || IRQ') || vSE') || vFIQ') || vIRQ')
      · simp only [hpend, Bool.false_eq_true, ↓reduceIte] at h
        rw [bind_okS (show (pure (FIQ', IRQ', SE', false, vFIQ', vIRQ', vSE') : SailM _) sp =
            .ok (FIQ', IRQ', SE', false, vFIQ', vIRQ', vSE') sp from rfl)] at h
        have hF : FIQ' = false := by cases FIQ' <;> simp_all
        have hI : IRQ' = false := by cases IRQ' <;> simp_all
        have hS : SE' = false := by cases SE' <;> simp_all
        have hvF : vFIQ' = false := by cases vFIQ' <;> simp_all
        have hvI : vIRQ' = false := by cases vIRQ' <;> simp_all
        have hvS : vSE' = false := by cases vSE' <;> simp_all
        simp only [hF, hI, hS, hvF, hvI, hvS, Bool.false_eq_true, ↓reduceIte,
          pure, EStateM.pure] at h ⊢
        cases h; rfl
      · exfalso
        have hbind : ∀ {α β : Type} {f : SailM α} {g : α → SailM β} {u w : State} {b : β},
            (f >>= g) u = .ok b w → ∃ a v, f u = .ok a v ∧ g a v = .ok b w := by
          intro α β f g u w b hm
          simp only [bind, EStateM.bind] at hm
          cases hf : f u with
          | error e v => rw [hf] at hm; cases hm
          | ok a v => rw [hf] at hm; exact ⟨a, v, rfl, hm⟩
        obtain ⟨⟨f1, i1, s1, it, vf1, vi1, vs1⟩, v, h1, h2⟩ := hbind h
        simp only [hpend, ↓reduceIte] at h1
        obtain ⟨_, _, _, h1'⟩ := hbind h1
        obtain ⟨_, _, _, h1''⟩ := hbind h1'
        cases h1''
        have hite : ∀ {b : Bool} {m₁ m₂ : SailM Unit} {u : State},
            (if b = true then m₁ >>= fun _ => pure true else m₂ >>= fun _ => pure true) u =
              .ok false t → False := by
          intro b m₁ m₂ u hm
          cases b <;> (obtain ⟨_, _, _, hm'⟩ := hbind hm; cases hm')
        exact hite h2

theorem pq_UsingAArch32 : PubQ (UsingAArch32 ()) :=
  ⟨by unfold UsingAArch32; q_step, of_spe (SpeQuery.SpeAuto.ArmFull.Functions.UsingAArch32 ())⟩

syntax "cpair_walk_poll " term:max term:max term:max : tactic
macro_rules
  | `(tactic| cpair_walk_poll $hV $hel $hnrw) => `(tactic| repeat' (first
    | (simp only [bind_assoc])
    | (refine cpair_bind (virt_cpair $hV $hel $hnrw _ _) (fun a b _ => ?_))
    | (refine cpair_bind (phys_cpair $hV $hel $hnrw _ _) (fun a b _ => ?_))
    | (refine cpair_bind_pq $hV pq_UsingAArch32 (fun a => ?_))
    | (simp only [undefined_bitvector_at, undefined_bool_at, PreSail.undefined_bitvector_at,
        PreSail.undefined_bool_at, pure_bind])
    | (refine cpair_bind (cpair_occLabel _) (fun a b h => ?_); subst h)
    | (apply cpair_bind_chooseAt; intro a)
    | (refine cpair_bind (cpair_readPstate $hel $hnrw) (fun a b h => ?_)
       obtain ⟨he, hn⟩ := h
       try simp only [he, hn])
    | (exact cpair_pure _ _ trivial)
    | (dsimp only)))

/-- The poll prefix pairs with unrelated values. -/
theorem poll_cpair (req : InterruptReq) (hV : ∀ l ∈ pollPubReads, l ∈ V)
    (hel : Loc.pstate .EL ∈ V) (hnrw : Loc.pstate .nRW ∈ V) :
    CPair V (fun _ _ => True) (tpiPoll64 req) (tpiPoll64 req) := by
  unfold tpiPoll64
  cpair_walk_poll hV hel hnrw

/-- **`TakePendingInterrupts req` returning `false`** at EL0 AArch64: equal `choiceState` and
`choiceOcc` from agreement on `V ⊇ pollPubReads ∪ {EL, nRW}` only. No agreement on
`__GIC_Pending`, the `PSTATE` masks, `_EDSCR` or `MDCCSR_EL0` is assumed. -/
theorem takePending_false_cpair (req : InterruptReq) (hV : ∀ l ∈ pollPubReads, l ∈ V)
    (hel : Loc.pstate .EL ∈ V) (hnrw : Loc.pstate .nRW ∈ V) {s₁ s₂ t₁ t₂ : State}
    (hu₁ : Debug.UserCtx s₁) (hu₂ : Debug.UserCtx s₂)
    (hreg : Agree V s₁.regs s₂.regs)
    (hcs : s₁.choiceState = s₂.choiceState) (hocc : s₁.choiceOcc = s₂.choiceOcc)
    (h₁ : TakePendingInterrupts req s₁ = .ok false t₁)
    (h₂ : TakePendingInterrupts req s₂ = .ok false t₂) :
    t₁.choiceState = t₂.choiceState ∧ t₁.choiceOcc = t₂.choiceOcc := by
  obtain ⟨-, -, hc, ho⟩ := poll_cpair req hV hel hnrw s₁ s₂ hreg hcs hocc _ _ _ _
    (tpi_false_eq_poll64 req hu₁ h₁) (tpi_false_eq_poll64 req hu₂ h₂)
  exact ⟨hc, ho⟩

end IsaWitness.ModelIface.Step.TwoRun.TpiPoll
end
