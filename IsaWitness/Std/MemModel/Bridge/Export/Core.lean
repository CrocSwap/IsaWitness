/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.ReadLogged
public import IsaWitness.Std.MemModel.Bridge.DCone.D024
public import IsaWitness.Std.MemModel.Bridge.ExecIface
public section
/-!
# AX-bridge export: the Arm model's memory effects are its logged memory events (D1589)

`topLevel_readLogged`: every run of `ArmFull.Functions.__TopLevel` is `ReadLogged`, hence
`MemReify`. Its event log is append-only, its final memory is the replay of the logged writes, and
memory is observed only through the logged reads. Proved for each of the 11,725 monadic functions
of the cone by direct proof terms (`Direct.lean`) in the generated modules under `DCone/`;
standard axioms only.

Boundary (P1): memory events carry no read value and `ReadLogged` relates memory only to the
bytes read. Linking access kinds (explicit/implicit, acquire/release, ifetch) and barriers to
the Cat event set is P1's work, not stated here.
-/

/- The cone is complete: each of its 11,725 monadic functions has its `RLDirect` lemma. -/
#rl_direct_check ArmFull.Functions.__TopLevel 11725

namespace IsaWitness.Std.MemModel.Bridge

theorem topLevel_readLogged {real : Type} [Sail.SailReal real] (x : Unit) :
    ReadLogged (ArmFull.Functions.__TopLevel (real := real) x) :=
  RLDirect.ArmFull.Functions.__TopLevel (real := real) x

theorem topLevel_memReify {real : Type} [Sail.SailReal real] (x : Unit) :
    MemReify (ArmFull.Functions.__TopLevel (real := real) x) :=
  (topLevel_readLogged (real := real) x).1

/-- **B3c for one cycle.** Under the deployment premise `HwISA` (Doug D1684: the hardware ran the
cycle from its initial state `s0` with some memory `m'` whose explicit reads gave its
observations), a `Cat.Consistent` execution realizing the hardware run `t` gives
`UserCycleSCRun`: the sequential Sail cycle from `s0` with `t`'s memory is the hardware's run
(result and final state up to the memory replay) and logs `t`'s log. -/
theorem topLevel_userCycleSCRun {real : Type} [Sail.SailReal real] (v : Variant) (t : HwTrace)
    (ex : CandidateExec (Thread.BEv t.bs)) (hR : RealizesTrace t ex) (hc : Cat.Consistent v ex)
    (hcov : ∀ e ∈ t.log, Thread.Covered Thread.armCls e)
    (hrange : ∀ e ∈ t.log, Thread.InRange e)
    (s0 : IsaWitness.Std.Kit.Closure.St) (m' : Mem)
    (hisa : HwISA (ArmFull.Functions.__TopLevel (real := real) ()) t s0 m') :
    UserCycleSCRun (ArmFull.Functions.__TopLevel (real := real) ()) t s0 m' :=
  userCycleSCRun _ (topLevel_readLogged ()) v t ex hR hc hcov hrange s0 m' hisa

/-- **THE B3 CONCLUSION** (end to end). If the deployment conforms (`ConformsTraceV2`: every
executed trace has a `Cat.Consistent` realizing execution with total `rf`), the bridge trace `x`
is executed, its log is covered and in range, and `HwISA` holds (Doug D1684), then the Sail cycle
from the hardware's initial state `s0` with `x`'s memory is the hardware's run (result and final
state up to the memory replay) and logs `x`'s log (`UserCycleSCRun`).
Scope (reviewer-2): `SingleThread` is not a hypothesis here, but `ConformsTraceV2` over these
single-agent Sail-format traces is only claimed for single-agent deployments: a write by another
agent (thread, DMA) to a byte the trace reads is not in `x.log`, so no realization exists. -/
theorem b3_userCycleSCRun {real : Type} [Sail.SailReal real] (C : ChipMemConfig)
    (Executes : Conformance.HwTrace → Prop) (hconf : Conformance.ConformsTraceV2 C Executes)
    (x : HwTrace) (hx : Executes (toIface x))
    (hcov : ∀ e ∈ x.log, Thread.Covered Thread.armCls e)
    (hrange : ∀ e ∈ x.log, Thread.InRange e)
    (s0 : IsaWitness.Std.Kit.Closure.St) (m' : Mem)
    (hisa : HwISA (ArmFull.Functions.__TopLevel (real := real) ()) x s0 m') :
    UserCycleSCRun (ArmFull.Functions.__TopLevel (real := real) ()) x s0 m' := by
  obtain ⟨ex, hR, hc⟩ := hconf (toIface x) hx
  exact topLevel_userCycleSCRun C.variant x ex (realizesV2_bridge C.variant x ex hR) hc hcov
    hrange s0 m' hisa

end IsaWitness.Std.MemModel.Bridge
