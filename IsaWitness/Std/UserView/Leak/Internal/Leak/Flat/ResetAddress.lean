/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Release.Premises.ResetFetch
public import IsaWitness.Std.Release.Setup.Internal.SeeResetPerInstruction
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatMapFrame

/-! # D369/A48: address separation through the SEE reset

`resetSeeState` writes only the decoder's SEE latch: memory is unchanged (`resetSeeState_mem`), and so is the
EL0 configuration at every address (`cfgAt_reset`, from `SeeScope.cfgAt_See`). By `FlatMapFrame`, descriptor
separation and EL0 physical injectivity transport both ways (`descDisjoint_reset`, `el0PAInjOn_reset`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
namespace IsaWitness.Std.Leak.ResetAddress
set_option autoImplicit false

public section

theorem resetSeeState_mem (s : State) : (resetSeeState s).mem = s.mem := by
  rw [resetSeeState_eq]

theorem cfgAt_reset (s : State) (q : BitVec 64) : cfgAt (resetSeeState s) q = cfgAt s q := by
  rw [resetSeeState_eq]
  exact SeeScope.cfgAt_See s seeResetValue q

theorem descDisjoint_reset {s : State} : DescDisjoint (resetSeeState s) ↔ DescDisjoint s :=
  ⟨fun h => FlatMapFrame.descDisjoint_of_cfg (fun q => (cfgAt_reset s q).symm) (resetSeeState_mem s).symm h,
    fun h => FlatMapFrame.descDisjoint_of_cfg (cfgAt_reset s) (resetSeeState_mem s) h⟩

theorem el0PAInjOn_reset {s : State} {S : BitVec 64 → Prop} :
    El0PAInjOn (resetSeeState s) S ↔ El0PAInjOn s S :=
  ⟨fun h => FlatMapFrame.el0PAInjOn_of_cfg (fun q => (cfgAt_reset s q).symm) (resetSeeState_mem s).symm h,
    fun h => FlatMapFrame.el0PAInjOn_of_cfg (cfgAt_reset s) (resetSeeState_mem s) h⟩

theorem el0ReadPA_reset (s : State) (q : BitVec 64) : el0ReadPA? (resetSeeState s) q = el0ReadPA? s q :=
  FlatMapFrame.el0ReadPA_of_cfg (cfgAt_reset s) (resetSeeState_mem s) q

end

end IsaWitness.Std.Leak.ResetAddress
