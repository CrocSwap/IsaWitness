/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FpStickyDefs
public import IsaWitness.Release.Export.AccessDecode
public import IsaWitness.ModelIface.Core.Export.UserUpdate
public import IsaWitness.Release.Export.UserFpOnlyBind

/-! # User L2 (M9) Sticky FPSR writes and FP-only execution prefixes. -/

@[expose] public noncomputable section
open IsaWitness.Release.Export.UserAccess
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects

namespace IsaWitness.Release.Export.Access
set_option autoImplicit false

theorem fpsrSets_bit (x : BitVec 64) (n : Nat) (h : fpsrCumulMask.getLsbD n = true) :
    FpsrSets x (Sail.BitVec.update x n 1#1) := by
  refine ⟨Sail.BitVec.update 0#64 n 1#1, ?_, ?_⟩
  · rw [IsaWitness.Std.Kit.BitFieldSummary.masked_update _ _ _ _ h, BitVec.zero_and]
  · exact IsaWitness.ModelIface.Core.update_one_or x n

theorem projRegsFP_setCumulative (s : State) (e : FPExc) :
    ProjRegsFP (projRegs s) (projRegs {s with regs := setCumulative e s.regs}) :=
  ⟨rfl, fpsrSets_bit s.regs.FPSR (cumulativeBit e) (by cases e <;> decide)⟩

theorem projRegsFP_setUfc (s : State) :
    ProjRegsFP (projRegs s) (projRegs {s with regs := setUfc s.regs}) :=
  ⟨rfl, fpsrSets_bit s.regs.FPSR 3 (by decide)⟩

end IsaWitness.Release.Export.Access
