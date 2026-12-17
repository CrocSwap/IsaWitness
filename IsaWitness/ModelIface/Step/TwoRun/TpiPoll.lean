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
set_option maxHeartbeats 1500000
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
       simp only [he, hn])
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

end IsaWitness.ModelIface.Step.TwoRun.TpiPoll
end
