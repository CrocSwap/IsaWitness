/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ExcCallsSveSme
public import IsaWitness.Std.Model.SimdAccess
public import IsaWitness.Std.Kit.VectorEnable
public import IsaWitness.Std.Kit.LoadStore.LS64V0
public import IsaWitness.Std.Cycle.Proof.S3El3Traps.Defs
import all IsaWitness.Std.Cycle.Proof.S3El3Traps.Defs

/-!
# S3: the EL3 trap residue of the exception calls

The census programs take three exception calls to EL3 whose enabling condition is EL3 state that L1 does not
constrain (the open EL3 configuration question):

* `fpAccessTrap 3`: the FP/SIMD access trap of `CPTR_EL3.TFP` (`SimdAccess.el3TrapEnabled`) with EL3 implemented;
* `takeException 3 …` for SVE/SME (`CPTR_EL3.EZ`/`ESM`, `VectorEnable.el3Blocked`) — `EL3VecTrap`;
* `takeException 3 …` for ST64BV0 (`SCR_EL3.EnAS0 = 0`, `LdstKit.scrAS0`) — `EL3As0Trap`.

`EL3TrapCall u e` collects exactly these calls (with the entry-kind side conditions of `ExcCallPremise`'s
`takeException` clause). `PartTakenQ` accepts `ExcCallPremise u e ∨ EL3TrapCall u e`, and `s3_partTaken_of_gaps`
carries the `EL3TrapCall` case as a named hypothesis, so the gap stays visible in the type.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception

namespace IsaWitness.Std.Cycle.Proof

public section

theorem el3VecTrap_iff {r : Regs} : EL3VecTrap r ↔
    (SimdAccess.hasEL3 r && (VectorEnable.el3Blocked false r || VectorEnable.el3Blocked true r)) = true := Iff.rfl

theorem el3VecTrap_of (stream : Bool) {r : Regs}
    (h : (SimdAccess.hasEL3 r && VectorEnable.el3Blocked stream r) = true) : EL3VecTrap r := by
  unfold EL3VecTrap; cases stream <;> simp_all

theorem el3As0Trap_iff {r : Regs} : EL3As0Trap r ↔ (Regime.haveEL r EL3 && LdstKit.scrAS0 r) = true := Iff.rfl

theorem el3TrapCall_fpAccessTrap {u : State} {el : BitVec 2} :
    EL3TrapCall u (.fpAccessTrap el) ↔ el = 3#2 ∧ (SimdAccess.hasEL3 u.regs && SimdAccess.el3TrapEnabled u.regs) = true :=
  Iff.rfl

theorem el3TrapCall_takeException {u : State} {el : BitVec 2} {rec : ExceptionRecord} {ret : BitVec 64} {off : Int} :
    EL3TrapCall u (.takeException el rec ret off) ↔
      el = 3#2 ∧ (EL3VecTrap u.regs ∨ EL3As0Trap u.regs) ∧ EntryLivenessKindExt rec.exceptype ∧
        rec.pavalid = false ∧ Exception.reportsFar rec.exceptype = false ∧
        (ExceptionClass.ofException rec.exceptype).writesFar = false := Iff.rfl

/-- The residue targets EL3 only: every `EL3TrapCall` names EL3. -/
theorem el3TrapCall_el3 {u : State} {e : Exc} (h : EL3TrapCall u e) :
    ∃ el, el = 3#2 ∧ (e = .fpAccessTrap el ∨ ∃ rec ret off, e = .takeException el rec ret off) := by
  cases e with
  | fpAccessTrap el => exact ⟨el, h.1, Or.inl rfl⟩
  | takeException el rec ret off => exact ⟨el, h.1, Or.inr ⟨rec, ret, off, rfl⟩⟩
  | _ => exact h.elim

/-- Negative control: no other exception call is in the residue (e.g. `SVC`). -/
theorem not_el3TrapCall_callSupervisor {u : State} {imm : BitVec 16} : ¬ EL3TrapCall u (.callSupervisor imm) :=
  fun h => h

/-- Negative control: an EL1 FP trap is not in the residue. -/
theorem not_el3TrapCall_fpAccessTrap_el1 {u : State} : ¬ EL3TrapCall u (.fpAccessTrap 1#2) :=
  fun h => absurd h.1 (by decide)

/-! ### Non-vacuity witnesses -/

/-- A register file with EL3 implemented and the given `CPTR_EL3`. -/
private noncomputable def el3Regs (cptr : BitVec 64) : Regs :=
  Register.FeatureImpl.set ((default : Regs).FeatureImpl.set (num_of_Feature .FEAT_AA64EL3).toNat true (by decide))
    (Register.CPTR_EL3.set cptr default)

/-- `el3VecTrap_of`'s hypothesis is satisfiable: EL3 implemented with `CPTR_EL3.EZ = 0`. -/
theorem el3VecTrap_of_sat : ∃ r : Regs, (SimdAccess.hasEL3 r && VectorEnable.el3Blocked false r) = true :=
  ⟨el3Regs 0#64, by decide⟩

/-- `EL3TrapCall` (the hypothesis of `el3TrapCall_el3`) is satisfiable: an EL3 FP trap with `CPTR_EL3.TFP = 1`. -/
theorem el3TrapCall_sat : ∃ (u : State) (e : Exc), EL3TrapCall u e :=
  ⟨{ (default : State) with regs := el3Regs 0x400#64 }, .fpAccessTrap 3#2, rfl, by decide⟩

/-- Negative control: with `CPTR_EL3 = 0` the FP trap is not in the residue (TFP clear). -/
theorem not_el3TrapCall_fp_tfp0 : ∃ u : State, SimdAccess.hasEL3 u.regs = true ∧ ¬ EL3TrapCall u (.fpAccessTrap 3#2) :=
  ⟨{ (default : State) with regs := el3Regs 0#64 }, by decide, fun h => absurd h.2 (by decide)⟩

end

end IsaWitness.Std.Cycle.Proof
