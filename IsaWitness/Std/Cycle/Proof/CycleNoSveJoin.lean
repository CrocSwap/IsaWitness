module
public import IsaWitness.Std.Cycle.Proof.SyncEndNoDataV3
public import IsaWitness.Std.UserView.Leak.Internal.Leak.NoSveAppend
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutV3
public import IsaWitness.Std.UserView.Cycle.Internal.CycleEpilogue
import all IsaWitness.Std.UserView.Cycle.Internal.CycleEpilogue
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutV3Defs
import all IsaWitness.Std.Cycle.OutcomeDefs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Leak
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section


theorem cycle_noSve_join {s x d t : State}
    (pre : EventsPrefix s x) (exec : EventsPrefix x d) (post : EventsPrefix d t)
    (ns : NoSveData s x) (nx : NoSveData x d) (nd : NoSveData d t) :
    EventsPrefix s t ∧ NoSveData s t ∧ runBytesV3 s t = runBytes s t := by
  have clean := NoSveData.append (pre.trans exec) post (NoSveData.append pre exec ns nx) nd
  exact ⟨(pre.trans exec).trans post, clean, runBytesV3_eq clean⟩

/-- The actual pre-fetch and mid-cycle phases preserve the log. The fetch
and decode-execute subruns supply the two remaining SVE exclusions. -/
theorem cycle_noSve_of_path {inv : InventoryWitnesses} {s r f x d t : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : S3HypBase inv s c acc)
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} (reach : ReachFetch s r drawn)
    (fetch : EventsPrefix r f) (nf : NoSveData r f)
    (step : StepReady f) (mid : userMid .__A64 w f = .ok () x)
    (exec : EventsPrefix x d) (nx : NoSveData x d)
    (finish : (SyncEnd d t ∧ CycleEpilogueReady d) ∨
      (StepReady d ∧ ∃ m, (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit) d = .ok () m ∧ userEnd m = .ok () t)) :
    EventsPrefix s t ∧ NoSveData s t ∧ runBytesV3 s t = runBytes s t := by
  obtain ⟨p, ns, _⟩ := reachFetch_noDataV3 H reach
  obtain ⟨q, nm, _⟩ := userMid_noDataV3 step mid
  have pre := (p.trans fetch).trans q
  have clean := NoSveData.append (p.trans fetch) q (NoSveData.append p fetch ns nf) nm
  rcases finish with ⟨sync, ready⟩ | ⟨ready, m, pmu, tail⟩
  · obtain ⟨post, nd, _⟩ := syncEnd_noDataV3 sync ready
    exact cycle_noSve_join pre exec post clean nx nd
  · obtain ⟨post, nd, _⟩ := retire_noDataV3 ready pmu tail
    exact cycle_noSve_join pre exec post clean nx nd

end
end IsaWitness.Std.Cycle.Proof
