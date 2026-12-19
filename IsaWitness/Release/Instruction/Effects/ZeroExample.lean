/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.UserZero
public import IsaWitness.ModelIface.Step.Export.UserMappedPage

public section
open ArmFull IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.Cycle.Proof.User.Effects
namespace IsaWitness.Release.Instruction.Effects
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

/-- Clear a nonzero byte immediately after the fetched word. Both the descriptor
    list and the successful translation are part of the example. -/
theorem clearNextByte :
    ∃ (s t : State) (acc : AccessDescriptor) (c : Translate.Cfg),
      s.mem.get? 0x20004 = some 1#8 ∧ ZeroImage 0x20004#56 1 s t ∧
      (translate c (memOf s) (accessOf acc true) s.regs._PC).reads = [0,0x1000,0x2000,0x3000] ∧
      (translate c (memOf s) (accessOf acc true) s.regs._PC).alts.isEmpty = false ∧
      (translate c (memOf s) (accessOf acc true) s.regs._PC).alts.all okAt = true := by
  let s := { start with mem := start.mem.insert 0x20004 1#8 }
  let acc := (ifetchAcc start).get (by decide +kernel)
  refine ⟨s, start, acc, config, ?_, ?_, ?_⟩
  · simp [s, Std.ExtHashMap.get?_eq_getElem?]
  · refine ⟨?_, ?_, rfl, rfl⟩
    · intro i hi
      have hi0 : i = 0 := by omega
      subst i
      rw [← Std.ExtHashMap.get?_eq_getElem?, start_get]
      decide +kernel
    · intro q h
      have ne : 0x20004 ≠ q := (h 0 (by decide)).symm
      simp [s, Std.ExtHashMap.getElem?_insert, ne]
  · have hs : memOf s = fun x => if x = 0x20004 then 1#8 else (lookup x).getD 0 := by
      funext x
      simp only [memOf, s, Std.ExtHashMap.getD_eq_getD_getElem?]
      rw [Std.ExtHashMap.getElem?_insert, ← start_get, Std.ExtHashMap.get?_eq_getElem?]
      by_cases h : x = 0x20004
      · subst x; simp
      · simp [h, Ne.symm h]
    rw [hs, show s.regs._PC = 0#64 by rfl]
    unfold acc
    decide +kernel

end IsaWitness.Release.Instruction.Effects
