module
public import IsaWitness.Std.Cycle.Proof.DescAtExec
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FlatInjTaken
import all IsaWitness.Std.Cycle.Outcome
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Leak IsaWitness.Std.UserView
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public theorem reachFetch_inj {inv : InventoryWitnesses} {s : IsaWitness.Std.State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : S3HypBase inv s c acc)
    {s4 : IsaWitness.Std.State} {drawn : __InstrEnc × BitVec 32}
    (hReach : ReachFetch s s4 drawn) {S : BitVec 64 → Prop}
    (hd : El0PAInjOn s S) :
    El0PAInjOn s4 S := by
  obtain ⟨ti, cfg⟩ := reachFetch_memTaken H hReach
  exact hd.of_taken ti cfg

public theorem reachFetch_writableInj {inv : InventoryWitnesses} {s : IsaWitness.Std.State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : S3HypBase inv s c acc)
    {s4 : IsaWitness.Std.State} {drawn : __InstrEnc × BitVec 32}
    (hReach : ReachFetch s s4 drawn) {S : BitVec 64 → Prop}
    (hd : El0PAInjOn s (fun y => S y ∧ (el0WritePA? s y).isSome)) :
    El0PAInjOn s4 (fun y => S y ∧ (el0WritePA? s4 y).isSome) := by
  obtain ⟨ti, cfg⟩ := reachFetch_memTaken H hReach
  exact hd.writable_of_taken ti cfg

public theorem reachExec_inj {inv : InventoryWitnesses} {s : IsaWitness.Std.State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : S3HypBase inv s c acc)
    {sF sX : IsaWitness.Std.State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hReach : ReachExec s sF sX drawn w) {S : BitVec 64 → Prop}
    (hd : El0PAInjOn s S) :
    El0PAInjOn sX S := by
  obtain ⟨ti, cfg⟩ := reachExec_memTaken H hReach
  exact hd.of_taken ti cfg

public theorem reachExec_writableInj {inv : InventoryWitnesses} {s : IsaWitness.Std.State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : S3HypBase inv s c acc)
    {sF sX : IsaWitness.Std.State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hReach : ReachExec s sF sX drawn w) {S : BitVec 64 → Prop}
    (hd : El0PAInjOn s (fun y => S y ∧ (el0WritePA? s y).isSome)) :
    El0PAInjOn sX (fun y => S y ∧ (el0WritePA? sX y).isSome) := by
  obtain ⟨ti, cfg⟩ := reachExec_memTaken H hReach
  exact hd.writable_of_taken ti cfg

end IsaWitness.Std.Cycle.Proof
