/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.Post5Split
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! E1 (EntryQ field reads): the ALLINT and PAN conditions are read in `post5` at states with
`post5`'s starting
configuration. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

source_projection_frame p5A_cfg : p5A using cfg
source_projection_frame p5N_cfg : fun (b : Bool) => p5N b using cfg
source_projection_frame p5M_cfg : fun (f : Bool) => p5M f using cfg

theorem cfg_of_rmte (a b : State) (h : rmte a = rmte b) : cfg a = cfg b := by
  simp only [rmte, Prod.mk.injEq] at h
  simp only [cfg, h.1]

/-- The ALLINT and PAN conditions are read in `post5` at states with the configuration `post5`
  starts from. -/
theorem post5_reads (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (f : Bool)
    (vo : Int)
    (spsr : BitVec 64) (u u' : State) (h : post5 el rec ret off false f vo spsr u = .ok () u') :
    (∃ (ua : State) (b : Bool) (ub : State), cfg ua = cfg u ∧ nmiCond el ua = .ok b ub) ∧
    (∃ (uc : State) (c : Bool) (ud : State), cfg uc = cfg u ∧ panCond uc = .ok c ud) := by
  rw [post5_split] at h
  obtain ⟨_, ua, h1, h⟩ := bind_ok h
  obtain ⟨b, ub, h2, h⟩ := bind_ok h
  obtain ⟨_, u3, h3, h⟩ := bind_ok h
  obtain ⟨_, u4, h4, h⟩ := bind_ok h
  obtain ⟨c, ud, h5, -⟩ := bind_ok h
  have c1 := p5A_cfg u; rw [h1] at c1
  have c2 : cfg ub = cfg ua := cfg_of_rmte _ _ (by
      have := nmi_rmte el ua; rw [h2] at this; exact this)
  have c3 := p5N_cfg b ub; rw [h3] at c3
  have c4 := p5M_cfg f u3; rw [h4] at c4
  exact ⟨⟨ua, b, ub, c1, h2⟩, ⟨u4, c, ud, c4.trans (c3.trans (c2.trans c1)), h5⟩⟩

end IsaWitness.Std.Exception

