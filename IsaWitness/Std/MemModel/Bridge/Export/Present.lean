/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.ExecIface
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Disjoint
public import IsaWitness.Cycle.Interface.MachinePrimitives
import IsaWitness.Std.MemModel.Bridge.InRange.Export
import IsaWitness.Std.MemModel.Bridge.Present.C04

/-!
# AX-bridge export: what the log of a completed machine cycle satisfies

`side_of_machineTop`: every byte of a classified read of a completed cycle was present in memory at
that read. It says nothing about instruction fetches and table walks; the proof below covers their
bytes too, but that form is not exported.
`mem_of_machineTop`: the memory after the cycle is the replay of its logged writes.
`covered_inRange`: with separate tables, table writes stay apart from the accessed bytes.

Not proved: anything about a cycle that ends in an error, about tags, or about more than one
thread. `covered_inRange` takes the origin facts of the cycle as hypotheses.
-/

/- The presence proof covers each of the 11,725 monadic functions of the cone. -/
set_option maxRecDepth 100000 in
#present_direct_check ArmFull.Functions.__TopLevel 11725

public section
namespace IsaWitness.Std.MemModel.Bridge.Present
open IsaWitness.Std IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.Thread IsaWitness.Std.ReadsPresent
open IsaWitness.Std.Kit.Closure (M St)
set_option autoImplicit false

private theorem topLevel_present {real : Type} [Sail.SailReal real] (x : Unit) :
    ReadsPresent (ArmFull.Functions.__TopLevel (real := real) x) :=
  Direct.F.ArmFull.Functions.__TopLevel (real := real) x

/-- Present bytes are the side condition of a trace that starts in its own memory. -/
private theorem side_of_bytesPresent : ∀ (es : List Sail.ConcurrencyInterfaceV1.Event) (m : Mem),
    BytesPresent m es → Side Thread.armCls m m es
  | [], _, _ => True.intro
  | e :: es, m, h => by
    refine ⟨?_, side_of_bytesPresent es _ h.2⟩
    have he := h.1
    cases e with
    | memRead pa n a kd b =>
      cases kd with
      | AK_ifetch u => exact fun _ _ => rfl
      | _ =>
        dsimp only
        split
        · exact fun i hi => ⟨he i hi, he i hi⟩
        · exact fun _ _ => rfl
    | _ => exact True.intro

/-- Every byte of a classified read (`armCls`: explicit accesses, SIMD, SVE, SME, DC ZVA, GCS) of a
completed cycle was present in memory. For instruction fetches and table walks `Side` only compares
the memory with itself here, so this statement says nothing about them. -/
theorem side_of_machineTop {real : Type} [Sail.SailReal real] {s t : St}
    (run : IsaWitness.Std.Cycle.machineTop real s = .ok () t) :
    Side armCls s.mem s.mem (t.events.toList.drop s.events.size) := by
  apply side_of_bytesPresent
  rcases (topLevel_present (real := real) ()).2 s with ok | ⟨_, _, bad⟩
  · change BytesPresent s.mem (newEvents s (IsaWitness.Std.Cycle.machineTop real s)) at ok
    rw [run] at ok
    exact ok
  · change IsaWitness.Std.Cycle.machineTop real s = _ at bad
    rw [run] at bad
    cases bad

/-- The memory after a completed cycle is the replay of its log. -/
theorem mem_of_machineTop {real : Type} [Sail.SailReal real] {s t : St}
    (run : IsaWitness.Std.Cycle.machineTop real s = .ok () t) :
    t.mem = replayWrites (t.events.toList.drop s.events.size) s.mem := by
  obtain ⟨d, e, m⟩ := (topLevel_present (real := real) ()).1 s
  change (finSt (IsaWitness.Std.Cycle.machineTop real s)).events.toList = _ at e
  change (finSt (IsaWitness.Std.Cycle.machineTop real s)).mem = _ at m
  rw [run] at e m
  change t.events.toList = s.events.toList ++ d at e
  change t.mem = replayWrites d s.mem at m
  rw [m, e]
  simp

/-- A log without unclassified writes meets the weaker condition on table writes. -/
theorem coveredTTW_of_all {log : List Sail.ConcurrencyInterfaceV1.Event}
    (h : ∀ e ∈ log, Covered armCls e) : CoveredTTW armCls log := coveredTTW_of_covered h

/-- The log of a machine cycle, under table separation and the origin facts of the cycle: table
writes stay apart from the bytes the program accesses, and every access lies below `2 ^ 64`. -/
theorem covered_inRange {real : Type} [Sail.SailReal real] {x : HwTrace} {s : State} {s0 : St}
    {m : Mem} (h : HwISA (IsaWitness.Std.Cycle.machineTop real) x s0 m)
    (tables : WalkDisj.ReadDescDisj s) (only : WalkDisj.OnlyTTWUnclassified x.log)
    (data : WalkDisj.ClsTouchesEl0 s x.log) (walk : WalkDisj.TTWWritesInWalk s x.log) :
    CoveredTTW armCls x.log ∧ ∀ e ∈ x.log, Thread.InRange e :=
  ⟨WalkDisj.coveredTTW_of_walkDisj tables only data walk, InRange.machineTop_hwISA_inRange real h⟩

end IsaWitness.Std.MemModel.Bridge.Present
end
