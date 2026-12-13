module
-- Core.Tools [T] (D665): the tactic syntax of Core.P Kit.LoadStore.Writeback, moved
-- verbatim, but with its Core.P lemma names fully qualified (as resolved at the Core.P site),
-- so they resolve to the ModelFacts shims where the tactic is used, without opens (no Core.P
-- import).
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.LoadStore.Single.Tactic
public import IsaWitness.ModelIface.Core.Interface.S1
public meta import Lean

public section

namespace IsaWitness.Std.LdstKit

set_option hygiene false in
macro "wb_spe_close" : tactic => `(tactic| (first | exact speTail_run _
                                                      | exact fun t =>
                                                            IsaWitness.Std.LdstKit.speTail_run t))

set_option hygiene false in
/-- The writeback and SPE tail, for either base. -/
macro "ldst_wb_close" hn:term : tactic => `(tactic|
  first
    | rw [IsaWitness.Std.LdstKit.wbTailSP_run _ $hn]
    | rw [IsaWitness.Std.LdstKit.wbTailX_run _ $hn])

set_option hygiene false in
/-- The EL0 side goal of the SP writeback, at the state after the register write. -/
macro "ldst_el0_close" hel:term : tactic => `(tactic|
  first
    | exact $hel
    | (split <;> exact $hel))

set_option hygiene false in
/-- The memory read, the register write, the writeback and the SPE tail, after the base address. -/
macro "ldst_loadw_tail" h:term "," hn:term "," hel:term : tactic => `(tactic| (
  simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true, bind_assoc,
      bind_map_left, Prog.run_call,
    Call.run, Mem.Call.run, rd64]
  show EStateM.bind _ _ _ = _
  simp only [EStateM.bind, dbytes]
  split
  · rename_i v s' hres
    have hel2 := IsaWitness.Std.LdstKit.read_ok_el0 hres $hel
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
    ldst_wb_close $hn
    · congr 1
      split <;> rename_i hz <;> simp (config := { decide := true }) only [writeX64, hz, ↓reduceIte]
                                                              <;> rfl
    all_goals ldst_el0_close hel2
  · rename_i e s' hres
    simp only [hres]))

set_option hygiene false in
/-- After the store data: the memory write, the writeback and the SPE tail. -/
macro "ldst_storew_after" hn:term "," hel:term : tactic => `(tactic| (
  simp (config := { decide := true }) only [storeData, ↓reduceIte, Sail.BitVec.castWidth_eq, dbytes,
                                Prog.run_call,
    Call.run, Mem.Call.run, bind_assoc]
  show EStateM.bind _ _ _ = _
  simp only [EStateM.bind]
  split
  · rename_i v s' hres
    have hel2 := IsaWitness.Std.LdstKit.store_ok_el0 _ _ _ _ _ _ hres $hel
    simp only [hres]
    ldst_wb_close $hn
    all_goals ldst_el0_close hel2
  · rename_i e s' hres
    simp only [hres]))

set_option hygiene false in
/-- The store data (`X[t]` or UNKNOWN), the memory write, the writeback and the SPE tail, after the
base address. -/
macro "ldst_storew_tail" h:term "," hn:term "," hel:term : tactic => `(tactic| (
  simp (config := { decide := true }) only [Bool.not_false, Bool.not_true, ↓reduceIte,
                                Bool.false_eq_true, bind_assoc,
    bind_map_left, Prog.run_peek, rd64, reduceCtorEq, storeDataProg]
  first
    | (refine (bind_okS (IsaWitness.Std.Regs.x_read8_total_spec _ _ $h)).trans ?_; ldst_storew_after
         $hn, $hel)
    | (refine (bind_okS (IsaWitness.Std.Regs.x_read16_total_spec _ _ $h)).trans ?_;
         ldst_storew_after $hn, $hel)
    | (refine (bind_okS (IsaWitness.Std.Regs.x_read32_total_spec _ _ $h)).trans ?_;
         ldst_storew_after $hn, $hel)
    | (refine (bind_okS (IsaWitness.Std.Regs.x_read64_total_spec _ _ $h)).trans ?_;
         ldst_storew_after $hn, $hel)
    | (refine IsaWitness.Std.LdstKit.unknown_run _ _ _ _ (fun v => ?_);
                                                          ldst_storew_after $hn, $hel)))

end IsaWitness.Std.LdstKit
end
