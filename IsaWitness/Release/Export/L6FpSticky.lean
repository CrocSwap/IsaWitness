/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6AccessDecode
public import IsaWitness.ModelIface.Core.Export.L6Update
public import IsaWitness.Release.Export.L6FpOnlyBind

/-! # L6 L2 (M9) Sticky FPSR writes and FP-only execution prefixes. -/

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.L6.L2

namespace IsaWitness.Release.Export.L6Access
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

def FpStop (p : Prog) : Prop :=
  ∀ {x s : State}, ExecW x s → ∀ {e t}, p.run s = .error (.User e) t →
    e = .Error_ExceptionTaken () ∧ CycleEpilogueReady t ∧ fpTrapExit t ∧
      ProjRegsFP (projRegs s) (projRegs t)

theorem AccessExit.of_fpStop {W : Footprint} {x : State} {p : Prog} (hp : FpStop p) :
    AccessExit W x p := by
  intro G _ s _ hi t
  constructor
  · intro e hr bad
    obtain ⟨rfl, _⟩ := hp hi.1.1.1 hr
    contradiction
  · intro hr _
    obtain ⟨_, ready, ec, eq⟩ := hp hi.1.1.1 hr
    exact ⟨ready, Or.inr ⟨ec, eq⟩⟩

end IsaWitness.Release.Export.L6Access
