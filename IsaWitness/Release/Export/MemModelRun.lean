/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.MemModelC2
public section
/-!
# The memory-model consumer theorem at run level (D1724, option A)

`seqAArch64_memory_of_run`: for every executed Sail-format run (a list of hardware cycles and
atomic OS/environment steps), every cycle starts from the sequential memory the previous steps
left, and is the Sail run of `__TopLevel` from the hardware's initial state with that memory
(`UserCycleSCRun`: result and final state up to the memory replay, and the log). Every atomic
step satisfies the OS contract's step relation `StepOK`. This is the concrete `SeqRunMem`; it
replaces the caller-chosen `SeqAArch64Memory` of the per-trace theorems on this path.

Premises:
* C2 (`ConformsTraceV2`) for the run's cycle traces;
* `HwISA` (Doug D1684, with `Side`'s scope) and `Covered`/`InRange` per cycle;
* O-RunChain and O-OSAtomic (`Conformance`, Doug D1724, option A: named, ledgered), at the
  generic start/end memory of a trace (`initMem`: its initial writes; `endMemG`: its co-last
  write per byte).
`SailFormat` is not a premise: the executed cycle traces are those of the executed runs.
Scope: single-agent cycles (`ConformsTraceV2`'s scope); the environment acts only through the
atomic steps.
-/

namespace IsaWitness.Release.Export.MemModelRun
set_option autoImplicit false
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge

/-- The start memory of a trace: the value of its initial write to each byte (0 if none). -/
noncomputable def initMem (tr : Conformance.HwTrace) (a : Addr) : BitVec 8 :=
  open Classical in
  if h : ∃ e, (tr.base.ev e).isInit = true ∧ (tr.base.ev e).loc = some a then
    ((tr.base.ev h.choose).val).truncate 8
  else 0

/-- The end memory of a trace: the value of its `co`-last write to each byte (`initMem` if the
byte has no `co`-maximal write). -/
noncomputable def endMemG (tr : Conformance.HwTrace) (a : Addr) : BitVec 8 :=
  open Classical in
  if h : ∃ w, (tr.base.ev w).isW = true ∧ (tr.base.ev w).loc = some a ∧
      ∀ w', ¬ tr.base.co w w' then
    ((tr.base.ev h.choose).val).truncate 8
  else initMem tr a

theorem initMem_toIface (x : HwTrace) : initMem (toIface x) = Thread.memFn x.mem := by
  funext a
  have hex : ∃ e, ((toIface x).base.ev e).isInit = true ∧
      ((toIface x).base.ev e).loc = some a :=
    ⟨.inr a, by simp [toIface, Thread.toExec, Thread.evOf]⟩
  unfold initMem
  rw [dite_cond_eq_true (eq_true hex)]
  have hs := hex.choose_spec
  revert hs
  generalize hex.choose = e
  intro hs
  cases e with
  | inl i => simp [toIface, Thread.toExec, Thread.evOf] at hs
  | inr b =>
    simp only [toIface, Thread.toExec, Thread.evOf, Option.some.injEq] at hs
    obtain ⟨_, rfl⟩ := hs
    simp [toIface, Thread.toExec, Thread.evOf]

/-- One step of a Sail-format run: a hardware cycle (its bridge trace, and the hardware's initial
state and memory for `HwISA`), or an atomic OS/environment step with its byte writes. -/
inductive SailStep where
  | cycle (x : HwTrace) (s0 : IsaWitness.Std.Kit.Closure.St) (m' : Mem)
  | atomic (who : Conformance.AtomicAgent) (writes : List (Addr × BitVec 8))

structure SailRun where
  init : Mem
  steps : List SailStep

def SailStep.toIface : SailStep → Conformance.HwRunStep
  | .cycle x _ _ => .cycle (Bridge.toIface x)
  | .atomic who ws => .atomic who ws

/-- The generic run of a Sail-format run. -/
def SailRun.toIface (R : SailRun) : Conformance.HwRunTrace :=
  ⟨Thread.memFn R.init, R.steps.map SailStep.toIface⟩

/-- The executed cycle traces: those of the cycles of the executed runs. -/
def CycleOf (ExecutesRun : SailRun → Prop) (tr : Conformance.HwTrace) : Prop :=
  ∃ (R : SailRun) (i : Nat) (x : HwTrace) (s0 : IsaWitness.Std.Kit.Closure.St)
    (m' : Mem), ExecutesRun R ∧
    R.steps[i]? = some (SailStep.cycle x s0 m') ∧ tr = toIface x

/-- The executed generic runs. -/
def RunOf (ExecutesRun : SailRun → Prop) (R' : Conformance.HwRunTrace) : Prop :=
  ∃ R, ExecutesRun R ∧ R' = R.toIface

/-- **The concrete run-level conclusion**: each cycle starts from the sequential memory and is the
Sail run of `__TopLevel` from its initial state with that memory (`UserCycleSCRun`); each atomic
step satisfies `StepOK`. -/
def SeqRunMem {real : Type} [Sail.SailReal real] (StepOK : Conformance.HwRunTrace → Nat → Prop)
    (R : SailRun) : Prop :=
  ∀ (i : Nat) (st : SailStep), R.steps[i]? = some st →
    match st with
    | .cycle x s0 m' => Thread.memFn x.mem = Conformance.memAt endMemG R.toIface i ∧
        UserCycleSCRun (ArmFull.Functions.__TopLevel (real := real) ()) x s0 m'
    | .atomic _ _ => StepOK R.toIface i

/-- **The memory-model consumer theorem at run level** (D1724, option A). -/
theorem seqAArch64_memory_of_run {real : Type} [Sail.SailReal real] (C : ChipMemConfig)
    (ExecutesRun : SailRun → Prop) (StepOK : Conformance.HwRunTrace → Nat → Prop)
    (hC2 : Conformance.ConformsTraceV2 C (CycleOf ExecutesRun))
    (hisa : ∀ R, ExecutesRun R → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (SailStep.cycle x s0 m') →
      HwISA (ArmFull.Functions.__TopLevel (real := real) ()) x s0 m')
    (hcov : ∀ R, ExecutesRun R → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (SailStep.cycle x s0 m') →
      ∀ e ∈ x.log, Thread.Covered Thread.armCls e)
    (hrange : ∀ R, ExecutesRun R → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (SailStep.cycle x s0 m') →
      ∀ e ∈ x.log, Thread.InRange e)
    (hchain : Conformance.RunChainObligation (RunOf ExecutesRun) initMem endMemG)
    (hos : Conformance.OSAtomicObligation (RunOf ExecutesRun) StepOK) :
    ∀ R, ExecutesRun R → SeqRunMem (real := real) StepOK R := by
  intro R hR i st hst
  cases st with
  | cycle x s0 m' =>
    have hx : CycleOf ExecutesRun (toIface x) := ⟨R, i, x, s0, m', hR, hst, rfl⟩
    have hstep : R.toIface.steps[i]? = some (.cycle (toIface x)) := by
      simp [SailRun.toIface, hst, SailStep.toIface]
    refine ⟨?_, b3_userCycleSCRun C _ hC2 x hx (hcov R hR i x s0 m' hst)
      (hrange R hR i x s0 m' hst) s0 m' (hisa R hR i x s0 m' hst)⟩
    rw [← initMem_toIface]
    exact hchain _ ⟨R, hR, rfl⟩ i _ hstep
  | atomic who ws =>
    exact hos _ ⟨R, hR, rfl⟩ i who ws (by simp [SailRun.toIface, hst, SailStep.toIface])

end IsaWitness.Release.Export.MemModelRun
