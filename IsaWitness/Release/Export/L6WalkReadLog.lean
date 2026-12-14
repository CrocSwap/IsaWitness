/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.L6WalkQuiet
public import IsaWitness.Cycle.Export.L6MemFetchP2

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false


open IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.Cycle.Proof.L6.L3A
variable [IsaWitness.ModelIface.Step.StepFacts]
variable [asf : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
theorem read_in_walk {c : Cfg} {m : PhysMem} {ac : Translate.Access} {va : BitVec 64}
    {alt : Alt} (ha : alt ∈ (translate c m ac va).alts)
    {events : List Event} (hlog : memAccesses events = accessesOf (translate c m ac va) alt.update)
    {pa n : Nat} {v k tag} (h : Event.memRead pa n v k tag ∈ events) :
    pa ∈ (translate c m ac va).reads := by
  have hm : (false, pa, n) ∈ memAccesses events :=
    List.mem_filterMap.mpr ⟨_, h, rfl⟩
  rw [hlog, accessesOf.eq_def, List.mem_append] at hm
  rcases hm with hr | hu
  · obtain ⟨x, hx, he⟩ := List.mem_map.mp hr
    have hxp : x = pa := (Prod.mk.inj (Prod.mk.inj he).2).1
    exact hxp ▸ hx
  · cases he : alt.update with
    | none => rw [he] at hu; cases hu
    | some u =>
      have hr := (asf.walkUpdateIsFlags c m ac va alt u ha he).2.1
      rw [he] at hu
      change (false, pa, n) ∈ [(false, u.addr, 8), (true, u.addr, 8)] at hu
      rcases List.mem_cons.mp hu with h0 | h1
      · have e : pa = u.addr := (Prod.mk.inj (Prod.mk.inj h0).2).1
        exact e.symm ▸ hr
      · cases List.mem_singleton.mp h1


end IsaWitness.Std.Leak.TypedMem
