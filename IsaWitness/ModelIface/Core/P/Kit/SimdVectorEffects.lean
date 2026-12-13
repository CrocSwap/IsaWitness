/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.SimdVectorStore
public import IsaWitness.ModelIface.Core.P.Kit.ScalarFP.EffectBounds.Defs
public import IsaWitness.ModelIface.Core.P.Kit.ScalarFP.EffectBounds

@[expose] public noncomputable section

/-! Static effects of V_set, shared by scalar FP arithmetic and SIMD/FP loads. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess IsaWitness.Std.VectorEnable
open IsaWitness.Std.Forms.ScalarFP (ProgramEffects)
set_option autoImplicit false

namespace IsaWitness.Std.SimdReg

variable {ws : List Loc} {cs : List CallKind} {ks : List Nat}

private theorem modeEffects {k : Bool → Prog} (tail : ∀ b, ProgramEffects ws cs ks (k b)) :
    ProgramEffects ws cs ks (askEL0Mode k) := by
  unfold askEL0Mode
  exact .test (.bump (.bumps _ (.test (.bump (.test (tail true) (tail false))) (tail false))))
    (.bumps _ (.test (.bump (.test (tail true) (tail false))) (tail false)))

private theorem vectorEnabledEffects {k : Bool → Prog} (tail : ∀ b, ProgramEffects ws cs ks (k b)) :
    ProgramEffects ws cs ks (askEnabled k) := by
  have query (stream : Bool) : ProgramEffects ws cs ks (queryMode stream k) := by
    let check3 := testRegs (fun r => hasEL3 r && el3Blocked stream r) (k false) (k true)
    have el3 : ProgramEffects ws cs ks check3 := .test (tail false) (tail true)
    let check2 := askEL2 fun active =>
      if active then testRegs (el2Blocked stream) (k false) check3 else check3
    have el2 : ProgramEffects ws cs ks check2 := by
      apply ProgramEffects.askEL2
      intro active
      cases active
      · exact el3
      · exact .test (tail false) el3
    let check1 := askHost fun host =>
      if host then check2 else testRegs (el1Blocked stream) (k false) check2
    have el1 : ProgramEffects ws cs ks check1 := by
      apply ProgramEffects.askHost
      intro host
      cases host
      · exact .test (tail false) el2
      · exact el2
    unfold queryMode
    refine .bump (modeEffects fun a32 => ?_)
    cases a32
    · exact el1
    · exact tail false
  unfold askEnabled
  exact .test (query true) (.test (query false) (tail false))

private theorem vectorSetupEffects (stream : Bool) {p : Prog} (tail : ProgramEffects ws cs ks p) :
    ProgramEffects ws cs ks (SimdLength.lengthSetup stream p) := by
  unfold SimdLength.lengthSetup
  refine .bump (ProgramEffects.askHost fun _ => ProgramEffects.askHost fun host => ?_)
  cases host
  · exact ProgramEffects.askEL2 (fun _ => tail)
  · exact tail

theorem writeV_effects {n : Nat} (dst : Fin 32) (value : Regs → BitVec n)
    (target : Loc.z dst ∈ ws) (draw : 514 ∈ ks) : ProgramEffects ws cs ks (writeV dst value) := by
  unfold writeV
  have store : ∀ (enabled : Bool), ProgramEffects ws cs ks (storeWith dst
        (fun s => value s.regs) (fun r => if enabled then SimdLength.lengthAt r else 128)) := by
    intro enabled
    refine .choose draw (fun _ => .setRegs ?_ .done)
    intro l hl
    exact (List.mem_singleton.mp hl).symm ▸ target
  exact .test (vectorSetupEffects true (vectorEnabledEffects store))
    (vectorSetupEffects false (vectorEnabledEffects store))

end IsaWitness.Std.SimdReg
