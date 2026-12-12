/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatMain
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.SveFlatRead
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.SveFlatWrite
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatMain
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatDefs
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Mem

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Leak.FlatLE

namespace IsaWitness.Std.Leak
set_option autoImplicit false

/-- A27-S covers the legacy calls and plain SVE byte loads and stores.
Only successful calls are related to the flat byte function. -/
public theorem memCallFlatV1S : MemCallFlatV1S := by
  intro α c hc s t v ready hinj hdis hrun
  rcases hc with old | fresh
  · exact memCallFlatV1 c old s t v (ready.1 old) hinj hdis hrun
  have hready := ready.2 fresh
  cases c with
  | read va n acc =>
    have hn : n = 1 := fresh.1
    subst n
    have hR := FlatRead.read_flatS (v := v) hready hdis hrun
    have hA : accVAs false (Mem.Call.read va 1 acc) = (List.range 1).map (va.toNat + ·) := by
      simp [accVAs, memAccs]
    have hB : accVAs true (Mem.Call.read va 1 acc) = [] := by simp [accVAs, memAccs]
    obtain ⟨hvis, hval⟩ := read_shape hR.1
    rw [hA, hB]
    exact ⟨hvis, fun f hf => ⟨f, ⟨hval f hf, rfl⟩, by simp, fun x hx _ => hR.2 x hx⟩⟩
  | write va n acc w =>
    have hn : n = 1 := fresh.1
    subst n
    have hB : accVAs true (Mem.Call.write va 1 acc w) = (List.range 1).map (va.toNat + ·) := by
      simp [accVAs, memAccs]
    have hA : accVAs false (Mem.Call.write va 1 acc w) = [] := by simp [accVAs, memAccs]
    rw [hB] at hinj
    have hW := FlatWrite.write_flatS (w := w) hready hinj hdis hrun
    rw [hA, hB]
    exact ⟨by simp, fun f _ => ⟨_, rfl, write_shape f hW.1, hW.2⟩⟩
  | _ => exact False.elim fresh

end IsaWitness.Std.Leak
