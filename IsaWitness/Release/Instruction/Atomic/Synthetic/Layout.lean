/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainReadOnly
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainWalk
public import IsaWitness.Release.Instruction.Atomic.Synthetic.Ram
public import IsaWitness.Release.Instruction.Atomic.Synthetic.InterruptState

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.Leak IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain
open IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainReadOnly
open IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainWalk
namespace IsaWitness.Release.Instruction.Atomic.Synthetic
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1700000

private def chainOk (m : PhysMem) (c : Translate.Cfg) : Bool :=
  (match c.tgx with | .TGx_4KB => true | _ => false) && c.iaBits == 48 && c.tableBase0 == 0 &&
  (readDesc m c.ee 0).toNat.testBit 0 && (readDesc m c.ee 0).toNat.testBit 1 &&
    c.nextTable (readDesc m c.ee 0).toNat == 0x1000 &&
  (readDesc m c.ee 0x1000).toNat.testBit 0 && (readDesc m c.ee 0x1000).toNat.testBit 1 &&
    c.nextTable (readDesc m c.ee 0x1000).toNat == 0x2000 &&
  (readDesc m c.ee 0x2000).toNat.testBit 0 && (readDesc m c.ee 0x2000).toNat.testBit 1 &&
    c.nextTable (readDesc m c.ee 0x2000).toNat == 0x3000 &&
  c.leafBase 3 (readDesc m c.ee 0x3000).toNat == 0x20000 && !(readDesc m c.ee
      0x3000).toNat.testBit 52

private theorem readDesc_zero (m : PhysMem) (ee : Bool) (a : Nat) (h : ∀ i < 8, m (a + i) = 0#8) :
    readDesc m ee a = 0#64 := by
  have h0 : m a = 0#8 := by simpa using h 0 (by decide)
  unfold readDesc
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, Nat.add_zero, h0, h 1 (by decide), h 2 (by decide),
      h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]
  cases ee <;> rfl

private def works (c : Cfg) : Bool :=
  chainOk byte c

private theorem both :
    (cfgAt st 0#64).any works = true ∧
    (cfgAt st 0xFFFF000000000000#64).any works = true := by decide +kernel

private theorem half (va : BitVec 64) : (cfgAt st va).any works = true := by
  rcases halves st va with h | h <;> rw [h]
  · exact both.1
  · exact both.2

private theorem layoutFrom (c : Cfg) (ok : works c = true) :
    ChainLayout c (memOf st) tbM tbM 0x20000 := by
  have hc := (show chainOk byte c = true from ok)
  rw [mem]
  simp only [chainOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', and_assoc] at hc
  obtain ⟨g, ia, b0, t00, t01, n0, t10, t11, n1, t20, t21, n2, lf, nc⟩ := hc
  refine chainLayout_iff.2 ⟨?_, ia, (by rw [b0]; rfl), ?_, ?_, ?_, ?_, ⟨lf, nc⟩, (by decide)⟩
  · revert g; cases c.tgx <;> intro g <;> first | rfl | cases g
  · intro l hl; simp only [tbM]; omega
  · intro l hl; simp only [tbM]; omega
  · intro l hl a h1 h2 h3 hne
    have hz : readDesc byte c.ee a = 0#64 := by
      apply readDesc_zero
      intro i hi
      unfold byte
      rw [ite_eq_right (by unfold tbM at *; omega)]
      rfl
    rw [hz]; decide
  · intro l hl
    have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact ⟨t00, t01, n0⟩
    · exact ⟨t10, t11, n1⟩
    · exact ⟨t20, t21, n2⟩


theorem layout (va : BitVec 64) (c : Cfg) (hc : cfgAt st va = some c) :
    ChainLayout c (memOf st) tbM tbM 0x20000 := by
  have ok := half va
  rw [hc] at ok
  exact layoutFrom c ok

theorem pendingMemory : pending.mem = st.mem := by
  have frame (s : State) :
      ({ s with regs := Register.__GIC_Pending.set (some .InterruptID_CNTP) s.regs } : State).mem =
        s.mem := rfl
  exact frame st

theorem pendingMemOf : memOf pending = memOf st := by
  unfold memOf
  rw [pendingMemory]

theorem pendingLayout (va : BitVec 64) :
    (cfgAt pending va).isSome ∧ ∀ c, cfgAt pending va = some c →
      ChainLayout c (memOf pending) tbM tbM 0x20000 := by
  have valid : (cfgAt pending 0#64).any works = true ∧
      (cfgAt pending 0xFFFF000000000000#64).any works = true := by decide +kernel
  have ok : (cfgAt pending va).any works = true := by
    rcases halves pending va with h | h <;> rw [h]
    · exact valid.1
    · exact valid.2
  constructor
  · cases e : cfgAt pending va <;> simp [e] at ok ⊢
  · intro c hc
    rw [hc] at ok
    rw [pendingMemOf]
    exact layoutFrom c ok

theorem total (va : BitVec 64) : (cfgAt st va).isSome := by
  have h := half va
  cases e : cfgAt st va <;> simp [e] at h ⊢

end IsaWitness.Release.Instruction.Atomic.Synthetic
