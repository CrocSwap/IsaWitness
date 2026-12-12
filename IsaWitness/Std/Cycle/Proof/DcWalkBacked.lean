/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Arch.Translate.Internal.L2.DcAddrLog
public import IsaWitness.Std.Cycle.Proof.DcVa.DcZeroScope
public import IsaWitness.Std.UserView.Leak.Internal.Leak.TypedSingleTrace
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.DataMemory
import all IsaWitness.Std.Kit.Translate.Internal.View
import all IsaWitness.Std.Arch.Translate.Defs.L2.Loop
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.Leak
set_option autoImplicit false

/-- The possible extra read belongs to the descriptor set too. -/
public theorem cache_read_mem {R : Translate.Result} {es : List Event} {up : Option LeafUpdate}
    (log : DcLog R es up) {pa n : Nat} {v k tag} (h : Event.memRead pa n v k tag ∈ es) :
    pa ∈ R.reads := by
  have hm : (false, pa, n) ∈ memAccesses es := List.mem_filterMap.mpr ⟨_, h, rfl⟩
  rw [log.1, accessesOf.eq_def, List.mem_append] at hm
  rcases hm with hr | hu
  · obtain ⟨x, hx, he⟩ := List.mem_map.mp hr
    have hxp : x = pa := (Prod.mk.inj (Prod.mk.inj he).2).1
    exact hxp ▸ hx
  · cases he : up with
    | none => rw [he] at hu; cases hu
    | some u =>
      rw [he] at hu
      change (false, pa, n) ∈ [(false, u.addr, 8), (true, u.addr, 8)] at hu
      rcases List.mem_cons.mp hu with h0 | h1
      · have e : pa = u.addr := (Prod.mk.inj (Prod.mk.inj h0).2).1
        exact e.symm ▸ log.2 u he
      · cases List.mem_singleton.mp h1

/-- Every byte of a logged cache descriptor is backed by ordinary RAM. -/
public theorem cache_walk_backed {W : Footprint} {sX s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (scope : DcScope s va acc c) {es : List Event} {up : Option LeafUpdate}
    (log : DcLog (translate c (memOf s) (accessOf acc true) va) es up)
    {pa n : Nat} {v k tag} (h : Event.memRead pa n v k tag ∈ es) :
    ∀ i < 8, BackedRam s (pa + i) :=
  takenInv_walkBacked ram (takenInv_of_execInvW inv) scope.cfg
    (inv.1.1.2.2.2.2.1 va) scope.kind.nonfetch pa (cache_read_mem log h)

end IsaWitness.Std.Leak

