/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.WriteBack.Rank
public import IsaWitness.Release.WriteBack.Single
public import IsaWitness.Release.WriteBack.Six
public import IsaWitness.Release.WriteBack.QuietUser
public import IsaWitness.Release.WriteBack.Barriers
public import IsaWitness.Release.WriteBack.Fetch
@[expose] public section
open IsaWitness.Release
namespace IsaWitness.Std.MemModel
open Bridge WriteBack
set_option autoImplicit false

/-! Full-run deployment premises. Logged predicates stay below the bridge for shadow
and replay lemmas. A client selects the runs, never the failure annotations.
Marks cover user steps (`.cycle`). Kernel and environment steps (`.atomic`)
record only their net writes. The model omits failed compares within those steps.
That such a compare has no other effect on user threads is part of what these premises assume.
For the RCW and RCWS instructions the manual contradicts itself on what a failed check may
write back; we follow the instruction pages (the value read). -/
namespace Conformance

def ConformsRunMT (C : ChipMemConfig) (runs : Computed.Runs) := Computed.MT C runs
def ConformsRunMTA (C : ChipMemConfig) (runs : Computed.Runs) := Computed.MTA C runs
def ConformsRunMTB (C : ChipMemConfig) (runs : Computed.Runs) := Computed.MTB C runs
def ConformsRunMTX (C : ChipMemConfig) (runs : Computed.Runs) := Computed.MTX C runs
def ConformsRunV2B (C : ChipMemConfig) (runs : RunTrace → Prop) := Computed.V2B C runs
def BarRun (v : Variant) (T : RunTrace) (t : Nat → Nat) (bars : Nat → List BarrierKind) :=
  Computed.BarRun v T t bars

/-- What a client shows about its own accesses. It uses the same marks as the premise about the
chip, also where a mark has no Release because the fetch is missing or ambiguous. -/
def UserCondition (v : Variant) (T : RunTrace) (t : Nat → Nat) :=
  WriteBack.UserCondition v T.toIface t (marks T)

/-- A client with no unpaired atomic reads can keep both of its logged obligations. -/
theorem userCondition_of_quiet {v : Variant} {T : RunTrace} {t : Nat → Nat}
    (q : Quiet (mt T.toIface t)) (old : LoggedUserCondition v T.toIface t) :
    UserCondition v T t := quiet_user q old

end Conformance

namespace Bridge
open Conformance
/-- All-agent boundaries on the chosen extension give forward communication on its collapse. -/
theorem crossAgentForward_of_blocks {v : Variant} {R : RunTrace} {thr : Nat → Nat}
    {wb : RunEv R.toIface → Prop} {ex : CandidateExec (Ev wb)}
    (hr : WriteBack.Realizes v (mt R.toIface thr) (marks R) wb ex)
    (hc : Cat.Consistent v ex)
    (hbb : Irreflexive (rPlus (rUnion (Cat.ob v ex) (onRoot (boundaryOrderMT R.toIface thr))))) :
    CrossAgentForward R.toIface thr (collapse ex) :=
  crossAgentForward_of_blocks_wb hr hc hbb
end Bridge
end IsaWitness.Std.MemModel
