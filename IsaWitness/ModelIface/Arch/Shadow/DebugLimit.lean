/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Shadow.DebugLimit.Defs
import IsaWitness.ModelIface.Arch.Shadow.DebugLimit.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.Base.Interface.Readiness

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# Shadow equivalences: debug count limit

`Readiness.debugCountLimit` restates the limit `C27cEnsureDebugConfig` computes before drawing the
breakpoint and
watchpoint counts: 64 with FEAT_Debugv8p9 and no AArch32 EL1, else 16.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
namespace IsaWitness.Std.Shadow
set_option autoImplicit false

set_option pilot.evalCompositionalNative false in
set_option maxHeartbeats 200000 in
drive_interface c27cLimit_native, c27cLimit_eq, c27cLimit_spec :
  fun (s : State) => c27cLimit s

/-- `debugCountLimit` is the limit `C27cEnsureDebugConfig` draws the debug counts below; computing
it changes no
state. -/
theorem c27cLimit_debugCountLimit (s : State) :
    c27cLimit s = .ok (debugCountLimit s.regs).toNat s ∧ (0 : Int) ≤ debugCountLimit s.regs := by
  rw [c27cLimit_spec s]
  unfold debugCountLimit
  have e1 : Int.toNatChecked (num_of_Feature .FEAT_Debugv8p9) = 185 := rfl
  have e2 : Int.toNatChecked (num_of_Feature .FEAT_AA32EL1) = 1 := rfl
  simp only [featureAt, e1, e2]
  by_cases h1 : s.regs.FeatureImpl[185]! = true <;> by_cases h2 : s.regs.FeatureImpl[1]! = true <;>
    simp_all

/-- `c27cLimit_debugCountLimit` stated on the model functions themselves. -/
theorem limit_model_debugCountLimit (s : State) :
    (do
      let w ← (do
          if (← Havev8p9Debug ()) then (do let w1 ← HaveAArch32EL EL1; pure (!w1)) else pure false :
        SailM Bool)
      pure (if w then (64 : Nat) else 16) : SailM Nat) s = .ok (debugCountLimit s.regs).toNat s :=
  (c27cLimit_debugCountLimit s).1

/-- THE LINK: `C27cEnsureDebugConfig` computes `c27cLimit` first and continues with its value (the
witness is the
model's own remaining body with `limit` abstracted, checked here against the model). With
`c27cLimit_debugCountLimit`,
the limit the model draws the debug counts below is `debugCountLimit`. -/
theorem c27cEnsureDebugConfig_factors : ∃ K : Nat → SailM Unit, C27cEnsureDebugConfig () = c27cLimit
    >>= K := by
  refine ⟨fun (limit : Nat) => (do
      let w__3 ← (( do readReg NUM_BREAKPOINTS ) : SailM Int )
      if ((w__3 == (Neg.neg 1)) : Bool)
      then
        (do
          let w__4 ← (( do
            ((fun n => Sail.Int.toNatChecked n) <$> ((undefined_range_at (← occLabel 17) 2 limit)))
                )
            : SailM Nat )
          writeReg NUM_BREAKPOINTS (w__4 : Nat))
      else (pure (()))
      let w__7 ← (( do
        if ((← do
             let w__5 ← (( do readReg NUM_BREAKPOINTS ) : SailM Int )
             (pure (((w__5 ≥b 2) : Bool)))) : Bool)
        then
          (do
            let w__6 ← (( do readReg NUM_BREAKPOINTS ) : SailM Int )
            (pure (((w__6 ≤b limit) : Bool))))
        else (pure false) ) : SailM Bool )
      ArmFull.assert w__7 "sail-inputs/29-armcert-c27c.sail:60.58-60.59"
      let w__8 ← (( do readReg NUM_WATCHPOINTS ) : SailM Int )
      if ((w__8 == (Neg.neg 1)) : Bool)
      then
        (do
          let w__9 ← (( do
            ((fun n => Sail.Int.toNatChecked n) <$> ((undefined_range_at (← occLabel 18) 2 limit)))
                )
            : SailM Nat )
          writeReg NUM_WATCHPOINTS (w__9 : Nat))
      else (pure (()))
      let w__12 ← (( do
        if ((← do
             let w__10 ← (( do readReg NUM_WATCHPOINTS ) : SailM Int )
             (pure (((w__10 ≥b 2) : Bool)))) : Bool)
        then
          (do
            let w__11 ← (( do readReg NUM_WATCHPOINTS ) : SailM Int )
            (pure (((w__11 ≤b limit) : Bool))))
        else (pure false) ) : SailM Bool )
      ArmFull.assert w__12 "sail-inputs/29-armcert-c27c.sail:64.58-64.59"
      let breakpoints ← (( do readReg NUM_BREAKPOINTS ) : SailM Int )
      ArmFull.assert ((breakpoints ≥b 2) && (breakpoints ≤b limit))
          "sail-inputs/29-armcert-c27c.sail:66.50-66.51"
      let w__13 ← (( do readReg __num_ctx_breakpoints ) : SailM Int )
      if ((w__13 == (Neg.neg 1)) : Bool)
      then
        (do
          let w__14 ← (( do
            ((fun n => Sail.Int.toNatChecked n) <$> ((undefined_range_at (← occLabel 19) 1
                breakpoints)))
            ) : SailM Nat )
          writeReg __num_ctx_breakpoints (w__14 : Nat))
      else (pure (()))
      let w__17 ← (( do
        if ((← do
             let w__15 ← (( do readReg __num_ctx_breakpoints ) : SailM Int )
             (pure (((w__15 ≥b 1) : Bool)))) : Bool)
        then
          (do
            let w__16 ← (( do readReg __num_ctx_breakpoints ) : SailM Int )
            (pure (((w__16 ≤b breakpoints) : Bool))))
        else (pure false) ) : SailM Bool )
      ArmFull.assert w__17 "sail-inputs/29-armcert-c27c.sail:70.76-70.77"
    : SailM Unit), ?_⟩
  unfold C27cEnsureDebugConfig c27cLimit
  simp only [bind_assoc, pure_bind]

end IsaWitness.Std.Shadow
