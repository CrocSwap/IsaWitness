/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.Covered.Cone.C017
public import IsaWitness.Std.MemModel.Bridge.ExecRun
public import IsaWitness.Cycle.Interface.MachinePrimitives
public noncomputable section
/-!
# Every valued write of a machine cycle is classified, a translation-table write, or an SPE/NV2
# write (D2695 intermediate, D2701)

NOT yet `Covered`: SPE profiling-buffer writes and NV2 register-memory writes remain as explicit
cases (`SepWrite`). Excluding them for cycles that start at EL0 is the next step (D2701 (2)).

`#cv_direct_check` checks that every monadic function of the call order of `__TopLevel` (but the
`inlineOK` ones, proved at each call site) has its generated `Covered.Gen` lemma. `machineTop` is
then proved the same way, and:
* `machineTop_covOrTTWOrSepLog`: every event the cycle `machineTop real` logs satisfies `CovOrTTW`;
* `covOrTTW_iff`: `CovOrTTW e` unfolded: `Thread.Covered armCls e`, or a valued `AK_ttw` write, or a
  valued SPE/NV2 write;
* `machineTop_hwISA_covOrTTWOrSep`: under `HwISA`, every event of the trace's log is one of the three.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.MemModel.Bridge

set_option Elab.async false
set_option maxRecDepth 100000
set_option autoImplicit false

#cv_direct_check ArmFull.Functions.__TopLevel 11721
#cv_direct_range IsaWitness.Std.Cycle.machineTop 0 100000

namespace IsaWitness.Std.MemModel.Bridge.Covered

/-- A valued translation-table write. -/
@[expose] def TTWWrite : Sail.ConcurrencyInterfaceV1.Event → Prop
  | .memWrite _ _ _ (.AK_ttw _) (some _) _ => True
  | _ => False

/-- A valued SPE profiling-buffer or NV2 register-memory write. -/
@[expose] def SepWrite : Sail.ConcurrencyInterfaceV1.Event → Prop
  | .memWrite _ _ _ kd (some _) _ => sepKind kd = true
  | _ => False

theorem covOrTTW_iff (e : Sail.ConcurrencyInterfaceV1.Event) :
    CovOrTTW e ↔ Thread.Covered Thread.armCls e ∨ TTWWrite e ∨ SepWrite e := by
  unfold CovOrTTW covb
  cases e with
  | memWrite pa n va kd v tg =>
    cases v with
    | none => simp [Thread.Covered]
    | some v =>
      cases kd with
      | AK_arch a => cases a <;> simp [Thread.Covered, Thread.armCls, TTWWrite, SepWrite, sepKind]
      | _ => simp [Thread.Covered, Thread.armCls, TTWWrite, SepWrite, sepKind]
  | _ => simp [Thread.Covered]

/-- Every event the machine cycle logs satisfies `CovOrTTW`, from any state. -/
theorem machineTop_covOrTTWOrSepLog (real : Type) [SailReal real] :
    CoveredLog (IsaWitness.Std.Cycle.machineTop real) :=
  Gen.IsaWitness.Std.Cycle.machineTop real

/-- Under `HwISA`, every event of the trace's log satisfies `CovOrTTW`. -/
theorem hwISA_covOrTTW {α : Type} {p : M α} (hp : CoveredLog p) {x : HwTrace} {s0 : St}
    {m' : Mem} (h : HwISA p x s0 m') : ∀ e ∈ x.log, CovOrTTW e := by
  intro e he
  rw [← h.1] at he
  exact hp.2 _ e he

/-- For a machine cycle under `HwISA`: every logged event is `Covered armCls`, a valued
translation-table write, or a valued SPE/NV2 write. -/
theorem machineTop_hwISA_covOrTTWOrSep (real : Type) [SailReal real] {x : HwTrace} {s0 : St}
    {m' : Mem} (h : HwISA (IsaWitness.Std.Cycle.machineTop real) x s0 m') :
    ∀ e ∈ x.log, Thread.Covered Thread.armCls e ∨ TTWWrite e ∨ SepWrite e :=
  fun e he => (covOrTTW_iff e).1 (hwISA_covOrTTW (machineTop_covOrTTWOrSepLog real) h e he)

end IsaWitness.Std.MemModel.Bridge.Covered
