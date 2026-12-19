/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Translation.FetchProjection
public import IsaWitness.Cycle.Proof.User.Translation.FlatMapFrame

@[expose] public noncomputable section

/-! # User Lane L3A (M5): `DescInjAtFetch` — `DescDisjoint` & `El0PAInjOn` across `ReachFetch` -/

open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak

namespace IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false

theorem descDisjoint_of_reachFetch
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.Arch.S3Interrupt.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    {canon inv : InventoryWitnesses} {s s4 : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}
    (H : S3HypG canon inv s c acc) (hreach : ReachFetch s s4 drawn)
    (h : DescDisjoint s) : DescDisjoint s4 := by
  obtain ⟨_, _, hm, _, hc⟩ := reachFetch_frame H hreach
  exact descDisjoint_of_cfg hc hm h

theorem el0PAInjOn_of_reachFetch
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.Arch.S3Interrupt.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    {canon inv : InventoryWitnesses} {s s4 : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {P : BitVec 64 → Prop}
    (H : S3HypG canon inv s c acc) (hreach : ReachFetch s s4 drawn)
    (h : El0PAInjOn s P) : El0PAInjOn s4 P := by
  obtain ⟨_, _, hm, _, hc⟩ := reachFetch_frame H hreach
  exact el0PAInjOn_of_cfg hc hm h

end IsaWitness.Cycle.Proof.User.Translation
