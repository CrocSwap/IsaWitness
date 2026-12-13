module
-- Core.Tools [T] (D665): the tactic syntax of Core.P Kit.LoadStore.Single, moved
-- verbatim, but with its Core.P lemma names fully qualified (as resolved at the Core.P site),
-- so they resolve to the ModelFacts shims where the tactic is used, without opens (no Core.P
-- import).
public import IsaWitness.ModelIface.Core.Interface.S1
public meta import Lean

public section

namespace IsaWitness.Std.LdstKit

set_option hygiene false in
/-- The memory read, the register write and the SPE tail, after the base address. `h : Rt.toNat <
32`. -/
macro "ldst_load_tail" h:term : tactic => `(tactic| (
  simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, bind_assoc, bind_map_left,
      Prog.run_call,
    Call.run, Mem.Call.run, rd64]
  show EStateM.bind _ _ _ = _
  simp only [EStateM.bind, dbytes]
  split
  · rename_i v s' hres
    simp (config := { decide := true }) only [hres, setX, Prog.run_setRegs, loadVal, ↓reduceIte,
                                  Bool.false_eq_true,
      reduceCtorEq]
    refine (bind_okS (s' := s') (a := ()) ?_).trans ?_
    · simp (config := { decide := true }) [ArmFull.assert, PreSail.assert, pure, EStateM.pure]
    show EStateM.bind _ _ _ = _
    simp only [EStateM.bind]
    first
      | rw [IsaWitness.Std.Regs.x_write64_total_spec _ _ _ $h]
      | rw [IsaWitness.Std.Regs.x_write32_total_spec _ _ _ $h]
    simp only []
    rw [IsaWitness.Std.LdstKit.speTail_run]
    congr 1
    split <;> rename_i hz <;> simp (config := { decide := true }) only [writeX64, hz, ↓reduceIte]
                                                            <;> rfl
  · rename_i e s' hres
    simp only [hres]))

set_option hygiene false in
/-- The data read, the memory write and the SPE tail, after the base address. `h : Rt.toNat < 32`.
-/
macro "ldst_store_tail" h:term : tactic => `(tactic| (
  simp (config := { decide := true }) only [Bool.not_false, ↓reduceIte, Bool.false_eq_true,
                                bind_assoc,
    bind_map_left, Prog.run_call, Prog.run_peek, Call.run, Mem.Call.run, rd64, reduceCtorEq]
  first
    | refine (bind_okS (IsaWitness.Std.Regs.x_read8_total_spec _ _ $h)).trans ?_
    | refine (bind_okS (IsaWitness.Std.Regs.x_read16_total_spec _ _ $h)).trans ?_
    | refine (bind_okS (IsaWitness.Std.Regs.x_read32_total_spec _ _ $h)).trans ?_
    | refine (bind_okS (IsaWitness.Std.Regs.x_read64_total_spec _ _ $h)).trans ?_
  simp (config := { decide := true }) only [storeData, ↓reduceIte, Sail.BitVec.castWidth_eq, dbytes]
  show EStateM.bind _ _ _ = _
  simp only [EStateM.bind]
  split
  · rename_i v s' hres
    simp only [hres]
    exact IsaWitness.Std.LdstKit.speTail_run s'
  · rename_i e s' hres
    simp only [hres]))

end IsaWitness.Std.LdstKit
end
