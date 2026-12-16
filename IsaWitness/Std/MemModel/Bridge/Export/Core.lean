/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.ReadLogged
public import IsaWitness.Std.MemModel.Bridge.DCone.D024
public import IsaWitness.Std.MemModel.Bridge.ExecRun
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

/-- **B3c for one cycle.** Under the deployment premise `HwISA` (the hardware ran the cycle from
some state whose explicit reads gave its observations), a `Cat.Consistent` execution realizing the
hardware run `t` gives `UserCycleSCRun`: the sequential Sail cycle from `t`'s memory logs `t`'s
log. -/
theorem topLevel_userCycleSCRun {real : Type} [Sail.SailReal real] (v : Variant) (t : HwTrace)
    (ex : CandidateExec (Thread.BEv t.bs)) (hR : RealizesTrace t ex) (hc : Cat.Consistent v ex)
    (hcov : ∀ e ∈ t.log, Thread.Covered Thread.armCls e)
    (hrange : ∀ e ∈ t.log, Thread.InRange e)
    (hisa : HwISA (ArmFull.Functions.__TopLevel (real := real) ()) t) :
    UserCycleSCRun (ArmFull.Functions.__TopLevel (real := real) ()) t :=
  userCycleSCRun _ (topLevel_readLogged ()) v t ex hR hc hcov hrange hisa

end IsaWitness.Std.MemModel.Bridge
