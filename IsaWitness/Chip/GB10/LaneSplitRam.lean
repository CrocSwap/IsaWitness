/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.LaneSplitBody
import all IsaWitness.Chip.GB10.LaneSplitBody
import all IsaWitness.Chip.GB10.LaneSplitBase
import all IsaWitness.Chip.GB10.LaneSplitLow
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Std.Cycle.ChainWalk
import all IsaWitness.Std.Cycle.DataMemory
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Defs
import all IsaWitness.Std.Kit.AddSubShift.Core.Defs
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Kit.UserView.Defs
import all IsaWitness.Std.Cycle.OutcomeDefs
public import IsaWitness.Chip.GB10.LaneSplitImage
import all IsaWitness.Chip.GB10.LaneSplitImage
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
open IsaWitness.Std.Forms.SimdStructure IsaWitness.Std.Forms.AddSubShift
namespace IsaWitness.Chip.GB10.LaneSplit
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 1800000

private theorem littleImage : accTypes.all (fun k => decide (runVal (BigEndian k) image = some false)) = true := by decide +kernel

private theorem imageRam : Cycle.DataMemoryBacked image := by
  refine Cycle.dataMemoryBacked_of_chain image tbM tbM 0x20000 ?_ ?_ ?_ (by decide) ?_ ?_ (by decide) ?_ ?_
  · intro va
    rcases cfg_half va with h | h <;> rw [h]
    · exact isSome_of_any chain_lo
    · exact isSome_of_any chain_hi
  · intro va c hc
    right
    rcases cfg_half va with h | h <;> rw [h] at hc
    · have := chain_lo; rw [hc] at this; exact layout_of_ok c this
    · have := chain_hi; rw [hc] at this; exact layout_of_ok c this
  · intro l hl; simp only [tbM]; omega
  · intro l hl i hi; apply backed; simp only [tbM]; omega
  · intro i hi; apply backed; omega
  · intro l hl; simp only [tbM]; omega
  · intro k; exact of_decide_eq_true (List.all_eq_true.mp littleImage k (mem_accTypes k))

public theorem ramSat : ∃ s : State, Cycle.DataMemoryBacked s ∧ Cycle.readWordLE s.mem 0x20000 = word ∧
    rd64 1#5 s.regs = 0xff8#64 ∧ (projRegs s).vlow 0 = 1#128 :=
  ⟨image,imageRam,atZero,by decide +kernel,by decide +kernel⟩

end IsaWitness.Chip.GB10.LaneSplit

