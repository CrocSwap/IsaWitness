/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.Simd.LoadPrefix

public section
namespace IsaWitness.Release.TwoRun.Simd
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.VectorEnable
set_option autoImplicit false

open IsaWitness.Std.LdstKit

/-- The complete pre-read transition after SEE consists only of labelled skips.
This lets a memory supplier reuse translation scope at decoder entry. -/
theorem read_sites (rn : BitVec 5) (s : State) :
    ∃ ks, readStart rn s = BtiStep.bumpsState ks s := by
  let r := s.regs
  let fp := hostSites r ++ (if hostAt r then [] else [2417]) ++ el2Sites r ++
    (if el2At r && el2TrapUsesFpen r then [2416] else [])
  let ks := fp ++ [4612, 4613, 769] ++ Mem.accVectorSites s.regs
  have pre : skipState (Mem.accVectorSites s.regs) (bumpState 769 (descriptorStart s)) =
      skipState ks s := by
    unfold ks
    rw [skipState_append, skipState_append]
    rfl
  unfold readStart
  simp only [pre]
  split
  · refine ⟨ks ++ [1352] ++ regime0Sites r ++ [667], ?_⟩
    change spCheckState (skipState ks s) = skipState _ s
    rw [spCheckState, skipState_regs]
    conv => rhs; rw [skipState_append, skipState_append, skipState_append]
    rfl
  · exact ⟨ks, rfl⟩

theorem read_frame (rn : BitVec 5) (s : State) :
    (readStart rn s).regs = s.regs ∧ (readStart rn s).mem = s.mem := by
  obtain ⟨ks, hk⟩ := read_sites rn s
  rw [hk]
  refine ⟨BtiStep.bumpsState_regs _ _, ?_⟩
  clear hk
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

end IsaWitness.Release.TwoRun.Simd
