/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.EL0.Pred
public import IsaWitness.Std.MemModel.Bridge.EL0.Top
public import IsaWitness.Std.MemModel.Bridge.Covered.Export
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Export
public import IsaWitness.Std.MemModel.Bridge.ExecRun
public import IsaWitness.Cycle.Interface.MachinePrimitives

public noncomputable section
/-!
# D2721 step d (`EL0/Export.lean`): EL0 no-NV2/SPE export to `machineTop` and `HwISA`

Takes `hTop : ZP EL0 TT (ArmFull.Functions.__TopLevel (real := real) () : M Unit)` as an explicit
hypothesis, so the export signatures stay fixed; `hTop_el0` discharges it (D2743), so a consumer passes
`hTop_el0 real`. `hTop_el0` comes from `ZPS` (`EL0/Pred.lean`: `ZP` plus "an SEE error is raised only
from an `EL0` state"), proved through the `EL0/Cone` chunks and `EL0/Top.lean` (`__DecodeExecute`, whose
SEE handler retries from that `EL0` state, then `__InstructionExecute` and `__TopLevel`). Zero `sorry`, zero
stubs, standard axioms `[propext, Classical.choice, Quot.sound]` only. Proves:

0. `hTop_el0`: `ZP EL0 TT (__TopLevel ())`, the `hTop` input of the theorems below.
1. `machineTop_el0`: `ZP EL0 TT (IsaWitness.Std.Cycle.machineTop real)`.
2. `sepWrite_nv2b_false`: every `Covered.SepWrite` event has `nv2b e = false`.
3. `hwISA_el0_nv2b`: under `HwISA p x s0 m'` and `EL0 s0`, every event in `x.log` satisfies
   `nv2b e = true`.
4. `machineTop_hwISA_el0_covOrTTW`: for a `machineTop` cycle starting at `EL0 s0` under `HwISA`,
   every event in `x.log` satisfies `Thread.Covered Thread.armCls e ∨ Covered.TTWWrite e`
   (excluding `SepWrite`).
5. 1c composition with `WalkDisj.Export`:
   - `machineTop_hwISA_el0_onlyTTWUnclassified`: discharges `WalkDisj.OnlyTTWUnclassified x.log`.
   - `machineTop_hwISA_el0_coveredTTW_of_walkDisj`: discharges `Thread.CoveredTTW Thread.armCls x.log`
     under `WalkDisj.ReadDescDisj`, `WalkDisj.ClsTouchesEl0`, and `WalkDisj.TTWWritesInWalk`.
   - `machineTop_hwISA_el0_exec_val_of_walkDisj`: end-to-end replay faithfulness (`exec_val_ttw`)
     for a `machineTop` cycle starting at `EL0 s0`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.Covered
open IsaWitness.Std.MemModel.Bridge.WalkDisj

set_option autoImplicit false

namespace IsaWitness.Std.MemModel.Bridge.EL0

/-- `hTop` (D2743): from an `EL0` state `__TopLevel` keeps no valued NV2/SPE writes and ends in
`TT`. Pass it as the `hTop` argument of the theorems below. -/
theorem hTop_el0 (real : Type) [SailReal real] : ZP EL0 TT (__TopLevel (real := real) () : M Unit) :=
  zp_of_zps (GenX.ArmFull.Functions.__TopLevel ())

/-- Lifting `ZP EL0 TT` from `__TopLevel` to `IsaWitness.Std.Cycle.machineTop real`. -/
theorem machineTop_el0 (real : Type) [SailReal real]
    (hTop : ZP EL0 TT (__TopLevel (real := real) () : M Unit)) :
    ZP EL0 TT (IsaWitness.Std.Cycle.machineTop real) :=
  hTop

/-- Every valued SPE/NV2 write (`Covered.SepWrite`) fails `nv2b`. -/
theorem sepWrite_nv2b_false (e : Sail.ConcurrencyInterfaceV1.Event)
    (hsep : SepWrite e) : nv2b e = false := by
  cases e with
  | memWrite pa n va kd v tg =>
    cases v with
    | none => cases hsep
    | some v =>
      cases kd with
      | AK_arch a =>
        cases a <;> simp [SepWrite, sepKind, nv2b] at hsep ⊢
      | _ => simp [SepWrite, sepKind] at hsep
  | _ => cases hsep

/-- Under `HwISA p x s0 m'` and `EL0 s0`, every event in `x.log` satisfies `nv2b e = true`. -/
theorem hwISA_el0_nv2b {α : Type} {p : M α} {B : St → Prop} (hp : ZP EL0 B p)
    {x : HwTrace} {s0 : St} {m' : Mem} (h : HwISA p x s0 m') (hEL0 : EL0 s0) :
    ∀ e ∈ x.log, nv2b e = true := by
  let s1 : St := { s0 with mem := m' }
  have hEL0' : EL0 s1 := el0_of_regs rfl hEL0
  obtain ⟨⟨d, hev, hnv⟩, _, _⟩ := hp s1 hEL0'
  have hlog : x.log = d := by
    rw [← h.1]
    unfold newEvents
    rw [hev]
    have hlen : s1.events.toList.length = s1.events.size := Array.length_toList
    rw [← hlen, List.drop_left]
  rw [hlog]
  exact hnv

/-- **1b main export**: for a `machineTop` cycle under `HwISA` starting from `EL0 s0`, every logged
event is either `Thread.Covered Thread.armCls e` or a valued translation-table write (`TTWWrite e`).
Valued SPE and NV2 writes (`SepWrite`) are ruled out. -/
theorem machineTop_hwISA_el0_covOrTTW (real : Type) [SailReal real]
    (hTop : ZP EL0 TT (__TopLevel (real := real) () : M Unit))
    {x : HwTrace} {s0 : St} {m' : Mem}
    (h : HwISA (IsaWitness.Std.Cycle.machineTop real) x s0 m')
    (hEL0 : EL0 s0) :
    ∀ e ∈ x.log, Thread.Covered Thread.armCls e ∨ TTWWrite e := by
  intro e he
  rcases machineTop_hwISA_covOrTTWOrSep real h e he with hcov | httw | hsep
  · exact Or.inl hcov
  · exact Or.inr httw
  · have htrue : nv2b e = true := hwISA_el0_nv2b (machineTop_el0 real hTop) h hEL0 e he
    have hfalse : nv2b e = false := sepWrite_nv2b_false e hsep
    exact False.elim (Bool.false_ne_true (hfalse.symm.trans htrue))

/-- Bridges `machineTop_hwISA_el0_covOrTTW` directly to `WalkDisj.OnlyTTWUnclassified x.log`. -/
theorem machineTop_hwISA_el0_onlyTTWUnclassified (real : Type) [SailReal real]
    (hTop : ZP EL0 TT (__TopLevel (real := real) () : M Unit))
    {x : HwTrace} {s0 : St} {m' : Mem}
    (h : HwISA (IsaWitness.Std.Cycle.machineTop real) x s0 m')
    (hEL0 : EL0 s0) :
    OnlyTTWUnclassified x.log := by
  intro e he
  rcases machineTop_hwISA_el0_covOrTTW real hTop h hEL0 e he with hcov | httw
  · exact Or.inl hcov
  · cases e with
    | memWrite pa n va kd v tg =>
      cases kd with
      | AK_ttw u =>
        cases u
        cases v with
        | none => cases httw
        | some v => exact Or.inr ⟨pa, n, va, v, tg, rfl⟩
      | _ => cases httw
    | _ => cases httw

/-- **1b + 1c(ii) composition**: discharges `Thread.CoveredTTW Thread.armCls x.log` for a
`machineTop` cycle starting at `EL0 s0` under `ReadDescDisj`, `ClsTouchesEl0`, and
`TTWWritesInWalk`. -/
theorem machineTop_hwISA_el0_coveredTTW_of_walkDisj (real : Type) [SailReal real]
    (hTop : ZP EL0 TT (__TopLevel (real := real) () : M Unit))
    {x : HwTrace} {s0 s : St} {m' : Mem}
    (h : HwISA (IsaWitness.Std.Cycle.machineTop real) x s0 m')
    (hEL0 : EL0 s0)
    (hdis : ReadDescDisj s)
    (hcls : ClsTouchesEl0 s x.log)
    (httw : TTWWritesInWalk s x.log) :
    Thread.CoveredTTW Thread.armCls x.log :=
  coveredTTW_of_walkDisj hdis (machineTop_hwISA_el0_onlyTTWUnclassified real hTop h hEL0) hcls httw

/-- **1b + 1c(ii) end-to-end replay faithfulness (`exec_val_ttw`)** for a `machineTop` cycle
starting at `EL0 s0`. -/
theorem machineTop_hwISA_el0_exec_val_of_walkDisj (real : Type) [SailReal real]
    (hTop : ZP EL0 TT (__TopLevel (real := real) () : M Unit))
    {x : HwTrace} {s0 s : St} {m' : Mem}
    (m : Std.ExtHashMap Nat (BitVec 8))
    (h : HwISA (IsaWitness.Std.Cycle.machineTop real) x s0 m')
    (hEL0 : EL0 s0)
    (hdis : ReadDescDisj s)
    (hcls : ClsTouchesEl0 s x.log)
    (httw : TTWWritesInWalk s x.log)
    (hrange : ∀ e ∈ x.log, Thread.InRange e)
    (i : Fin (Thread.bytesOfLog Thread.armCls x.log m 0 0).length) :
    Thread.evVal (Thread.memFn m) (.inl i) =
      (Thread.bytesOfLog Thread.armCls x.log m 0 0)[i].val :=
  exec_val_ttw_of_walkDisj m hdis (machineTop_hwISA_el0_onlyTTWUnclassified real hTop h hEL0)
    hcls httw hrange i

end IsaWitness.Std.MemModel.Bridge.EL0
