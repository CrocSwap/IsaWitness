/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Agreement.CycleEnd.KitDefs
public import IsaWitness.ModelIface.Step.Agreement.Internal.SpeQueryAgreement
public import IsaWitness.ModelIface.Step.Projection.Internal.RegisterAgreement
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Kit.EvKnownI

/-!
# `ModelIface.Step.Agreement.Internal.CycleEnd.Kit`: `__CycleEnd` agreement kit (D2278(3), piece 1)

The claim (`Statement`): every effect of `__CycleEnd ()` is a function of the input set `cycReads`,
for every start state with `EDECR.PME = 0` (`PmeOff`, part of `Debug.Off`). Two runs from states
that agree on `cycReads` and on any larger register set `V`, with equal non-register state, end
with the same outcome, agreement on `V` and equal non-register state (`GuardedRequires`).

`cycReads` lists, by class, the timing counters (`timingReads`, named), trace-determined PMU, SPE
and interrupt state (`traceReads`), implementation constants (`featureReads`), configuration and
enable registers (`configReads`), and `PSTATE.EL` and `PSTATE.nRW` (`pstateReads`). It holds no
general-purpose, SIMD/SVE or `FFR` register, no `_PC` and not `NZCV` (`cycReads_disj_*`, by
`decide`). `PSTATE` is read whole by the model; `pstate_bind` accepts such a read only when the
continuation depends on `EL` and `nRW` alone (`k p = k (elNrw p)`, checked by `rfl` at each read).

The guard is needed: with `EDECR.PME = 1` the PMU-overflow halt (`Halt DebugHalt_EDBGRQ`, in
`CheckForPMUOverflow`) enters Debug state, which reads and writes the SIMD/SVE registers and `_PC`.
-/

noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL
open IsaWitness.Std.UserView.RegisterAgreement
open Regime SimdAccess

namespace IsaWitness.Std.Debug.CycleEnd
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
@[expose] public section








/-- `cycReads` holds no general-purpose register. -/
theorem cycReads_disj_gpr :
    (((List.finRange 31).map Loc.gpr).all fun l => cycReads.all fun w => !w.overlaps l) = true := by
  decide


/-- `cycReads` holds no SIMD/SVE register (`Z`, its `V` view, `P`). -/
theorem cycReads_disj_simd :
    (((List.finRange 32).map Loc.z ++ (List.finRange 32).map Loc.vlow ++
      (List.finRange 16).map Loc.p).all fun l => cycReads.all fun w => !w.overlaps l) = true := by
  decide


/-- `cycReads` holds neither `NZCV`, `FFR` nor `_PC`. -/
theorem cycReads_disj_flags_ffr_pc :
    (([.nzcv, .field ._FFR, .field ._PC] : List Loc).all
      fun l => cycReads.all fun w => !w.overlaps l && !l.overlaps w) = true := by
  decide






/-- No observable is a timing location. -/
theorem obsWrites_disj_timing :
    (obsWrites.all fun l => timingLocs.all fun w => !w.overlaps l && !l.overlaps w) = true := by
  decide



private theorem resRel_mono {α : Type} {V W : List Loc} (sub : ∀ l ∈ W, l ∈ V)
    {M : State → State → Prop} :
    ∀ r r' : EStateM.Result (Sail.Error exception) State α, ResRel V M r r' → ResRel W M r r'
  | .ok _ _, .ok _ _, ⟨e, a, m⟩ => ⟨e, fun l hl => a l (sub l hl), m⟩
  | .error _ _, .error _ _, ⟨e, a, m⟩ => ⟨e, fun l hl => a l (sub l hl), m⟩
  | .ok _ _, .error _ _, h => h.elim
  | .error _ _, .ok _ _, h => h.elim




/-- `obsPub` has neither `__GIC_Pending` nor `EventRegister`. -/
theorem obsPub_no_irq :
    ((obsPub.all fun l =>
        l != .bOption_InterruptID .__GIC_Pending && l != .bBitVec_1 .EventRegister)
      && obsPub.length == 15) = true := by
  decide


/-- The public-observable form follows from `Statement`. -/
theorem obsPubStatement_of_statement (h : Statement) : ObsPubStatement :=
  fun s t g agree rel =>
    resRel_mono (fun _ hl => List.mem_append_right _ hl) _ _
      (h _ (fun _ hl => List.mem_append_left _ hl) s t g agree rel)


/-- The observable form follows from `Statement`. -/
theorem obsStatement_of_statement (h : Statement) : ObsStatement :=
  fun s t g agree rel =>
    resRel_mono (fun _ hl => List.mem_append_right _ hl) _ _
      (h _ (fun _ hl => List.mem_append_left _ hl) s t g agree rel)


variable [IsaWitness.ModelIface.Step.StepFacts]

/-- An unguarded agreement is a guarded one. -/
theorem GuardedRequires.of_requires {G : State → Prop} {reads : List Loc} {α : Type}
    {p : SailM α} (h : ActionRequires reads p) : GuardedRequires G reads p :=
  fun _ mem s t _ agree rel => actionRequires_run h mem s t agree rel


/-- A larger read set keeps an agreement. -/
theorem actionRequires_mono {R R' : List Loc} {α : Type} {p : SailM α}
    (sub : ∀ l ∈ R, l ∈ R') (h : ActionRequires R p) : ActionRequires R' p := by
  unfold ActionRequires
  intro V mem
  exact actionRequires_run h (fun l hl => mem l (sub l hl))


/-! ## The agreement closure over `cycReads` -/


theorem cycClosed : ClosedRL (Agree cycReads) @CycAg := actionRequires_closed cycReads



theorem elNrw_agree {V : List Loc} {a b : Regs} (h : Agree V a b)
    (hm : ∀ l ∈ pstateReads, l ∈ V) : elNrw a.PSTATE = elNrw b.PSTATE := by
  have e1 := agree_pstateField h .EL (hm _ (by decide))
  have e2 := agree_pstateField h .nRW (hm _ (by decide))
  simp only [PField.get] at e1 e2
  simp only [elNrw, e1, e2]


/-- A whole-`PSTATE` read whose continuation reads only `EL` and `nRW`. -/
theorem pstate_bind {α : Type} (k : ProcState → SailM α)
    (hk : ∀ p, k p = k (elNrw p)) (h : ∀ p, CycAg (k p)) :
    CycAg (readReg Register.PSTATE >>= k) := by
  show ActionRequires cycReads _
  unfold ActionRequires
  intro V mem a b agree rel
  change ResRel V SameNonRegs (k a.regs.PSTATE a) (k b.regs.PSTATE b)
  rw [hk a.regs.PSTATE, hk b.regs.PSTATE,
    elNrw_agree agree (fun l hl => mem _ (by revert hl; decide +revert))]
  exact actionRequires_run (h _) mem a b agree rel


theorem Auto.ArmFull.Functions.IsFeatureImplemented (f : Feature) :
    CycAg (IsFeatureImplemented f) := by
  show ActionRequires cycReads _
  unfold ActionRequires
  intro V mem
  exact feature_agreement (mem _ (by decide)) f


/-- One step of the `CycAg` closure: an `EL`/`nRW` `PSTATE` read, a named register read (its
location in `cycReads`, by `decide`) or write, a known callee, a primitive, or an unfolding. -/
macro "cyc_step" : tactic => `(tactic| repeat'

  first

  | (refine pstate_bind _ (fun _ => rfl) (fun _ => ?_))

  | ((first | ev_head ArmFull.readReg | ev_head ArmFull.writeReg

                  | ev_head PreSail.readReg | ev_head PreSail.writeReg);

      change ActionRequires cycReads _;

      raw_register_with pstate_subset (by fail "PSTATE is read whole") resolving decide)

  | rl_heads cycClosed resolving (intro _ _ _; fail "unnamed read")

  | ev_known_i IsaWitness.Std.Debug.CycleEnd.Auto

  | rl_prims cycClosed resolving (intro _ _ _; fail "unnamed read")

  | ev_unfold_head

  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))


/-! ## Sub-lemma: `SPECycle` -/


omit [IsaWitness.ModelIface.Step.StepFacts] in
theorem speCycReads_sub : ∀ l ∈ speCycReads, l ∈ cycReads := by decide


private def SpeCycAg {α : Type} (p : SailM α) : Prop := ActionRequires speCycReads p


private theorem speCycClosed : ClosedRL (Agree speCycReads) @SpeCycAg :=
  actionRequires_closed speCycReads


private theorem SpeCyc.ArmFull.Functions.IsFeatureImplemented (f : Feature) :
    SpeCycAg (IsFeatureImplemented f) := by
  show ActionRequires speCycReads _
  unfold ActionRequires
  intro V mem
  exact feature_agreement (mem _ (by decide)) f


local macro "spe_cyc_step" : tactic => `(tactic| repeat'

  first

  | ((first | ev_head ArmFull.readReg | ev_head ArmFull.writeReg

                  | ev_head PreSail.readReg | ev_head PreSail.writeReg);

      change ActionRequires speCycReads _;

      raw_register_with pstate_subset (by fail "PSTATE is not read") resolving decide)

  | rl_heads speCycClosed resolving (intro _ _ _; fail "unnamed read")

  | ev_known_i IsaWitness.Std.Debug.CycleEnd.SpeCyc

  | rl_prims speCycClosed resolving (intro _ _ _; fail "unnamed read")

  | ev_unfold_head

  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))


private theorem SpeCyc.ArmFull.Functions.SetInterruptRequestLevel (i : InterruptID) (l : Signal) :
    SpeCycAg (SetInterruptRequestLevel i l) := by
  unfold _root_.ArmFull.Functions.SetInterruptRequestLevel
  spe_cyc_step


/-- `SPECycle ()` (the SPE sample counters and the `PMBIRQ` line) is a function of the six
`speCycReads` locations. -/
theorem speCycle_requires : ActionRequires speCycReads (SPECycle ()) := by
  show SpeCycAg _
  unfold SPECycle HaveStatisticalProfiling
  spe_cyc_step


theorem Auto.ArmFull.Functions.SPECycle (u : Unit) : CycAg (SPECycle u) := by
  cases u
  exact actionRequires_mono speCycReads_sub speCycle_requires


end
end IsaWitness.Std.Debug.CycleEnd
