/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.AccDescASIMD
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFPPair.Defs
import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFPPair.Defs
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFPLoad

@[expose] public noncomputable section

/-! Exact shared setup and addressing of the SIMD/FP pair forms. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.MemStep IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

namespace VectorPairAddressing

theorem drawSites (mode : VectorPairAddressing) (size : VectorPairSize) :
    (mode.draws size).map Prod.fst = mode.sites := by
  cases mode <;> rfl

end VectorPairAddressing

private theorem discardVectorDraws_run (draws : List (Nat × Nat)) (s : State) :
    discardVectorDraws draws s = .ok () (BtiStep.bumpsState (draws.map Prod.fst) s) := by
  induction draws generalizing s with
  | nil => rfl
  | cons draw draws ih =>
    obtain ⟨site, width⟩ := draw
    simp only [discardVectorDraws, Bind.bind, EStateM.bind, occLabel_run,
      BtiStep.bumpsState, List.map_cons, List.foldl_cons]
    exact ih (bumpState site s)

private theorem sameMemReady {s t : State} (ready : MemReady s) (same : t.regs = s.regs) :
    MemReady t := by
  constructor <;> rw [same]
  · exact ready.el0
  · exact ready.nRW
  · exact ready.noAArch32Above
  · exact ready.aa64el0
  · exact ready.securityEncoding
  · exact ready.implementationParameters

theorem pairPrefix_run (mode : VectorPairAddressing) (size : VectorPairSize) (op : MemOp) (rn :
    BitVec 5)
    (m : AccessDescriptor → BitVec 64 → SailM Unit) (k : AccessDescriptor → BitVec 64 → Prog)
    (s : State) (ready : MemReady s) (tail : ∀ acc base t, t.regs = s.regs → m acc base t = (k acc
        base).run t) :
    pairPrefixModel mode size op rn m s = (pairPrefix mode op rn k).run s := by
  rw [pairPrefix, ← checkFpen_run _ s ready.el0 ready.noAArch32Above ready.aa64el0]
  unfold pairPrefixModel CheckFPEnabled64
  cases h : AArch64_CheckFPEnabled () s with
  | error e t => simp only [Bind.bind, EStateM.bind, h]
  | ok value t =>
    cases value
    let drawn := BtiStep.bumpsState mode.sites t
    have setup : discardVectorDraws (mode.draws size) t = .ok () drawn := by
      rw [discardVectorDraws_run, VectorPairAddressing.drawSites]
    have agree : drawn.regs = s.regs :=
      (BtiStep.bumpsState_regs _ _).trans
        (checkFPEnabled_regs _ _ ready.el0 ready.noAArch32Above ready.aa64el0 h)
    have descriptor := createAccDescASIMD_run op mode.nonTemp (mode.writeback || rn.toNat != 31)
      drawn (sameMemReady ready agree)
    let out := skipState (accVectorSites drawn.regs) (bumpState 769 drawn)
    have outAgree : out.regs = s.regs := by simp only [out, skipState_regs, bump_regs, agree]
    simp only [Bind.bind, EStateM.bind, h, setup, BtiStep.run_bumps, accASIMDProg_run]
    change _ = (_ : Prog).run out
    simp only [descriptor]
    exact vectorBase_runWith rn _ _ out (sameMemReady ready outAgree)
      (fun base t agree' => tail _ base t (agree'.trans outAgree))


end IsaWitness.Std.LdstKit
