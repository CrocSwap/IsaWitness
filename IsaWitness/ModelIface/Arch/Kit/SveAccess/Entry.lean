/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.Drive

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
namespace IsaWitness.Std.SveAccess
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess Regime
set_option autoImplicit false
set_option maxRecDepth 14000

theorem enterTrap_handoff (kind : Exception) (code : BitVec 25) (target : BitVec 2) (s : State) :
    ∃ record before, record.exceptype = kind ∧ record.pavalid = false ∧
        IsaWitness.Std.Exception.Drive.Same s before ∧
      (enterTrap kind code target).run s = AArch64_TakeException target record s.regs._PC 0 before
          := by
  let record : ExceptionRecord := {(syndrome s).1 with exceptype := kind, syndrome := code}
  let before := (syndrome s).2
  refine ⟨record, before, ?_, ?_, ?_, ?_⟩
  · unfold record
    cases (syndrome s).1
    rfl
  · change (syndrome s).1.pavalid = false
    unfold syndrome
    dsimp only
    split <;> rfl
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [enterTrap_run]
    have addr := thisInstrAddr_run before
    simp only [exceptionSyndrome_run, bind, EStateM.bind, addr, record, before, syndrome_regs]
end IsaWitness.Std.SveAccess
end
