/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainReadOnly
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainWalk
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.PropsAddr
public import IsaWitness.Release.Instruction.Atomic.Synthetic.Slots
public import IsaWitness.Cycle.Interface.UserMemFetch

public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.Leak IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.ModelIface.Arch.L3A.Chain
namespace IsaWitness.Release.Instruction.Atomic.Synthetic
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1700000

private def checkLeaf (c : Cfg) : Bool :=
  let a := c.attrs ⟨false, true, false, true⟩ (readDesc byte c.ee (tbM 3)).toNat
  !a.forceNC && (a.mairByte == 0xff#8 || a.mairByte == 0xf0#8)

private theorem bothWB :
    (cfgAt st 0#64).any checkLeaf = true ∧
    (cfgAt st 0xFFFF000000000000#64).any checkLeaf = true := by decide +kernel

theorem writeBack : WBMap st := by
  intro va c hc ac hf _ alt ha pa a ng gp ok
  have L : ChainLayoutData c (memOf st) tbM tbM 0x20000 := layout va c hc
  obtain ⟨r, l, addr, d, t, _, hw, rfl⟩ := IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.PropsAddr.ok_alt_src ha ok
  obtain ⟨rfl, rfl, rfl⟩ := (IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainWalk.walk_good L va).2 l addr d t (by rw [hw])
  simp only [okAltOf, Outcome.ok.injEq] at ok
  obtain ⟨_, rfl, _⟩ := ok
  have chk : (cfgAt st va).any checkLeaf = true := by
    rcases IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainReadOnly.halves st va with h | h <;> rw [h]
    · exact bothWB.1
    · exact bothWB.2
  rw [hc] at chk
  change checkLeaf c = true at chk
  rw [mem]
  have eq : c.attrs ac = c.attrs ⟨false, true, false, true⟩ := by
    funext d
    simp only [Cfg.attrs, hf]
  rw [eq]
  simp only [checkLeaf, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at chk
  refine ⟨chk.1, ?_⟩
  rcases chk.2 with h | h
  · right; rw [h]; decide
  · exact .inl h

end IsaWitness.Release.Instruction.Atomic.Synthetic
