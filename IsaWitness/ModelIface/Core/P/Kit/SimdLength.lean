/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLength
public import IsaWitness.ModelIface.Core.P.Model.EndOfDecode

@[expose] public noncomputable section

-- CORE: The model rounds each control-register bound down to an implemented power-of-two vector
-- length.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 4096

namespace IsaWitness.Std.SimdLength


theorem maximumNonStreaming_run (s : State) :
    MaxImplementedVL () s = .ok (maximumNonStreamingVectorLength s.regs) s := by
  cases h : featureAt s.regs .FEAT_SME_FA64 <;>
    simp [MaxImplementedVL, maximumNonStreamingVectorLength, h, feature_run, bind,
      EStateM.bind, PreSail.readReg_apply, pure, EStateM.pure]

theorem maximumStreaming_run (s : State) :
    MaxImplementedSVL () s = .ok (Register.__max_implemented_smeveclen.get s.regs) s := rfl

theorem lift_ok {α β : Type} (m : SailM α) (s t : State) (a : α) (h : m s = .ok a t) :
    ((liftM m : SailME β α) : SailM (Except (Sail.Error exception ⊕ β) α)) s = .ok (.ok a) t := by
  show (EStateM.bind m (fun x => EStateM.pure (Except.ok (ε := Sail.Error exception ⊕ β) x))) s = _
  simp [EStateM.bind, EStateM.pure, h]

theorem implementedNonStreaming_run (s : State) (i : Nat) (hi : i < 16)
    (hm : ValidImplementedVectorLength (maximumNonStreamingVectorLength s.regs)) :
    ImplementedSVEVectorLength ((i + 1) * 128 : Int) s =
      .ok (roundedLength ((i + 1) * 128 : Int) (maximumNonStreamingVectorLength s.regs)) s := by
  have h := maximumNonStreaming_run s
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10
      ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  simp only [ValidImplementedVectorLength, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm | hm | hm | hm <;> rw [hm] at h ⊢
  all_goals
    have hl := lift_ok (β := Int) _ _ _ _ h
    rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        | rfl | rfl | rfl <;>
      simp only [ImplementedSVEVectorLength, SailME.run, PreSail.PreSailME.run, bind, EStateM.bind,
        ExceptT.bind, ExceptT.run, ExceptT.mk, hl, ExceptT.bindCont] <;>
      rfl


theorem implementedStreaming_run (s : State) (i : Nat) (hi : i < 16)
    (hm : ValidImplementedVectorLength (Register.__max_implemented_smeveclen.get s.regs)) :
    ImplementedSMEVectorLength ((i + 1) * 128 : Int) s =
      .ok (roundedLength ((i + 1) * 128 : Int) (Register.__max_implemented_smeveclen.get s.regs)) s
          := by
  have h := maximumStreaming_run s
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10
      ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  simp only [ValidImplementedVectorLength, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm | hm | hm | hm <;> rw [hm] at h ⊢
  all_goals
    have hl := lift_ok (β := Int) _ _ _ _ h
    rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        | rfl | rfl | rfl <;>
      simp only [ImplementedSMEVectorLength, SailME.run, PreSail.PreSailME.run, bind, EStateM.bind,
        ExceptT.bind, ExceptT.run, ExceptT.mk, hl, ExceptT.bindCont] <;>
      rfl


end IsaWitness.Std.SimdLength
