/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg

@[expose] public section

-- CORE: `footprint_frame` closes `Footprint.restore fp before after = before` when `after` is
-- `before` updated by register writes at locations of `fp` (CycleAmbient is unfolded; unfold
-- another footprint first). A fixed simp set: footprint and location copies, register references,
-- and RegMap set/get laws. Kernel-checked like any simp proof.

namespace IsaWitness.Std.Kit.Tools.FootprintFrame

/-- Close a register-footprint frame goal `Footprint.restore fp before after = before`; fails unless
closed. Tries
the set without `regmap_set_comm` first: with one written key per bank the overwrite / self laws
suffice, and the
permutation lemma compares (AC-orders) the written values, which is slow when they are large. -/
macro "footprint_frame" : tactic => `(tactic| first
  | (simp [IsaWitness.Std.Footprint.restore, IsaWitness.Std.CycleAmbient,
  IsaWitness.Std.Loc.copy, Sail.ConcurrencyInterfaceV1.RegisterRef.set,
      Sail.ConcurrencyInterfaceV1.RegisterRef.get,
  ArmFull.Regs.ref_BitVec_1, ArmFull.Regs.ref_BitVec_128, ArmFull.Regs.ref_BitVec_16,
      ArmFull.Regs.ref_BitVec_2, ArmFull.Regs.ref_BitVec_32, ArmFull.Regs.ref_BitVec_4,
          ArmFull.Regs.ref_BitVec_56, ArmFull.Regs.ref_BitVec_64, ArmFull.Regs.ref_BitVec_8,
              ArmFull.Regs.ref_Bool, ArmFull.Regs.ref_gpr, ArmFull.Regs.ref_Int,
                  ArmFull.Regs.ref_Option_InterruptID, ArmFull.Regs.ref_Signal,
                      ArmFull.Regs.ref_Vector_BitVec_32_16, ArmFull.Regs.ref_Vector_BitVec_32_31,
                          ArmFull.Regs.ref_Vector_BitVec_32_4, ArmFull.Regs.ref_Vector_BitVec_64_16,
                              ArmFull.Regs.ref_Vector_BitVec_64_32,
                                  ArmFull.Regs.ref_Vector_BitVec_64_4,
                                      ArmFull.Regs.ref_Vector_BitVec_64_64,
                                          ArmFull.Regs.ref_Vector_BitVec_64_7,
                                              ArmFull.Regs.ref_Vector_Bool_32, 
  IsaWitness.Std.UserView.LocAlg.regmap_set_set, IsaWitness.Std.UserView.LocAlg.regmap_set_self,
  IsaWitness.Std.UserView.LocAlg.regmap_set_get] <;> done)
  | (simp [IsaWitness.Std.Footprint.restore, IsaWitness.Std.CycleAmbient,
  IsaWitness.Std.Loc.copy, Sail.ConcurrencyInterfaceV1.RegisterRef.set,
      Sail.ConcurrencyInterfaceV1.RegisterRef.get,
  ArmFull.Regs.ref_BitVec_1, ArmFull.Regs.ref_BitVec_128, ArmFull.Regs.ref_BitVec_16,
      ArmFull.Regs.ref_BitVec_2, ArmFull.Regs.ref_BitVec_32, ArmFull.Regs.ref_BitVec_4,
          ArmFull.Regs.ref_BitVec_56, ArmFull.Regs.ref_BitVec_64, ArmFull.Regs.ref_BitVec_8,
              ArmFull.Regs.ref_Bool, ArmFull.Regs.ref_gpr, ArmFull.Regs.ref_Int,
                  ArmFull.Regs.ref_Option_InterruptID, ArmFull.Regs.ref_Signal,
                      ArmFull.Regs.ref_Vector_BitVec_32_16, ArmFull.Regs.ref_Vector_BitVec_32_31,
                          ArmFull.Regs.ref_Vector_BitVec_32_4, ArmFull.Regs.ref_Vector_BitVec_64_16,
                              ArmFull.Regs.ref_Vector_BitVec_64_32,
                                  ArmFull.Regs.ref_Vector_BitVec_64_4,
                                      ArmFull.Regs.ref_Vector_BitVec_64_64,
                                          ArmFull.Regs.ref_Vector_BitVec_64_7,
                                              ArmFull.Regs.ref_Vector_Bool_32, 
  IsaWitness.Std.UserView.LocAlg.regmap_set_set, IsaWitness.Std.UserView.LocAlg.regmap_set_self,
  IsaWitness.Std.UserView.LocAlg.regmap_set_get, IsaWitness.Std.UserView.LocAlg.regmap_set_comm]
      <;> done))

/-- `footprint_frame`, then (for writes reordered against the footprint copies of the same bank) the
same simp set
followed by extensionality on each register map: `funext`, unfold `RegMap.set`, split, `simp_all`.
-/
macro "footprint_frame_ext" : tactic => `(tactic| first
  | footprint_frame
  | (simp [IsaWitness.Std.Footprint.restore, IsaWitness.Std.CycleAmbient,
  IsaWitness.Std.Loc.copy, Sail.ConcurrencyInterfaceV1.RegisterRef.set,
      Sail.ConcurrencyInterfaceV1.RegisterRef.get,
  ArmFull.Regs.ref_BitVec_1, ArmFull.Regs.ref_BitVec_128, ArmFull.Regs.ref_BitVec_16,
      ArmFull.Regs.ref_BitVec_2, ArmFull.Regs.ref_BitVec_32, ArmFull.Regs.ref_BitVec_4,
          ArmFull.Regs.ref_BitVec_56, ArmFull.Regs.ref_BitVec_64, ArmFull.Regs.ref_BitVec_8,
              ArmFull.Regs.ref_Bool, ArmFull.Regs.ref_gpr, ArmFull.Regs.ref_Int,
                  ArmFull.Regs.ref_Option_InterruptID, ArmFull.Regs.ref_Signal,
                      ArmFull.Regs.ref_Vector_BitVec_32_16, ArmFull.Regs.ref_Vector_BitVec_32_31,
                          ArmFull.Regs.ref_Vector_BitVec_32_4, ArmFull.Regs.ref_Vector_BitVec_64_16,
                              ArmFull.Regs.ref_Vector_BitVec_64_32,
                                  ArmFull.Regs.ref_Vector_BitVec_64_4,
                                      ArmFull.Regs.ref_Vector_BitVec_64_64,
                                          ArmFull.Regs.ref_Vector_BitVec_64_7,
                                              ArmFull.Regs.ref_Vector_Bool_32, 
  IsaWitness.Std.UserView.LocAlg.regmap_set_set, IsaWitness.Std.UserView.LocAlg.regmap_set_self,
  IsaWitness.Std.UserView.LocAlg.regmap_set_get] <;>
      (funext k; simp only [Sail.ConcurrencyInterfaceV1.RegMap.set]; (repeat' split)
          <;> simp_all) <;> done)
  -- PSTATE fields (.pstate f locations): PField.get / set laws, tried only after the paths above.
  | (simp [IsaWitness.Std.Footprint.restore, IsaWitness.Std.CycleAmbient,
  IsaWitness.Std.Loc.copy, IsaWitness.Std.PField.set, IsaWitness.Std.PField.get,
      Sail.ConcurrencyInterfaceV1.RegisterRef.set, Sail.ConcurrencyInterfaceV1.RegisterRef.get,
  ArmFull.Regs.ref_BitVec_1, ArmFull.Regs.ref_BitVec_128, ArmFull.Regs.ref_BitVec_16,
      ArmFull.Regs.ref_BitVec_2, ArmFull.Regs.ref_BitVec_32, ArmFull.Regs.ref_BitVec_4,
          ArmFull.Regs.ref_BitVec_56, ArmFull.Regs.ref_BitVec_64, ArmFull.Regs.ref_BitVec_8,
              ArmFull.Regs.ref_Bool, ArmFull.Regs.ref_gpr, ArmFull.Regs.ref_Int,
                  ArmFull.Regs.ref_Option_InterruptID, ArmFull.Regs.ref_Signal,
                      ArmFull.Regs.ref_Vector_BitVec_32_16, ArmFull.Regs.ref_Vector_BitVec_32_31,
                          ArmFull.Regs.ref_Vector_BitVec_32_4, ArmFull.Regs.ref_Vector_BitVec_64_16,
                              ArmFull.Regs.ref_Vector_BitVec_64_32,
                                  ArmFull.Regs.ref_Vector_BitVec_64_4,
                                      ArmFull.Regs.ref_Vector_BitVec_64_64,
                                          ArmFull.Regs.ref_Vector_BitVec_64_7,
                                              ArmFull.Regs.ref_Vector_Bool_32, 
  IsaWitness.Std.UserView.LocAlg.regmap_set_set, IsaWitness.Std.UserView.LocAlg.regmap_set_self,
  IsaWitness.Std.UserView.LocAlg.regmap_set_get] <;>
      (funext k; simp only [Sail.ConcurrencyInterfaceV1.RegMap.set]; (repeat' split)
          <;> simp_all) <;> done))

end IsaWitness.Std.Kit.Tools.FootprintFrame
