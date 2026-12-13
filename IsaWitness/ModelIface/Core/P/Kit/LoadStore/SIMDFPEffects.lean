/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFPEffects.Defs
import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFPEffects.Defs
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFPLoad
public import IsaWitness.ModelIface.Core.P.Kit.SimdVectorEffects

public noncomputable section

/-! Static effects of SIMD/FP load and store programs before adding the decoder's BTI wrapper. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.ScalarFP (ProgramEffects)
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit

private theorem speEffects (load : Bool) : VectorEffects load speSIMDFPTail :=
  .test (.setRegs (fun _ h => List.mem_append_left _ h) .done) .done

theorem vectorBase_effects {ws : List Loc} {cs : List CallKind} {ks : List Nat}
    (alignment : CallKind.spAlignmentFault ∈ cs) (rn : BitVec 5) (k : BitVec 64 → Prog)
    (tail : ∀ addr, ProgramEffects ws cs ks (k addr)) :
    ProgramEffects ws cs ks (baseProg rn k) := by
  unfold baseProg
  split
  · have after : ProgramEffects ws cs ks (.peek (fun r => r.SP_EL0) k) := .peek tail
    unfold spCheckProg
    have action : ProgramEffects ws cs ks (.test (fun s => spBad s.regs)
        (.call (fun _ => .exc .spAlignmentFault) (fun _ => .peek (fun r => r.SP_EL0) k))
        (.peek (fun r => r.SP_EL0) k)) := .test (.call (fun _ => alignment) (fun _ => after)) after
    exact .bump ⟨.skip action.writes, .skip action.calls, .skip action.choices⟩
  · exact .peek tail

theorem vectorPrefix_effects (load : Bool) (op : MemOp) (rn : BitVec 5)
    (k : AccessDescriptor → BitVec 64 → Prog) (tail : ∀ acc a, VectorEffects load (k acc a)) :
    VectorEffects load (vectorUnsignedPrefix op rn k) := by
  have access : CallKind.fpAccessTrap ∈ vectorCalls load := by cases load <;> decide
  have descriptor : 769 ∈ vectorChoices load := by cases load <;> decide
  have alignment : CallKind.spAlignmentFault ∈ vectorCalls load := by cases load <;> decide
  unfold vectorUnsignedPrefix vectorImmediatePrefix vectorMemoryBaseProg accASIMDProg
  refine ProgramEffects.checkFpen access (.bump (.bump (.choose descriptor (fun seed => ?_))))
  have acc : VectorEffects load
      (.peek (accASIMD0 op false (rn.toNat != 31) seed) (fun v => baseProg rn (k v))) :=
    .peek (fun v => vectorBase_effects alignment rn (k v) (tail v))
  exact ⟨.skip acc.writes, .skip acc.calls, .skip acc.choices⟩

theorem storeVector_effects (size : VectorTransferSize) (rt : Fin 32) (address : BitVec 64)
    (acc : AccessDescriptor) : VectorEffects false (storeVector size rt address acc) :=
  .peek (fun _ => .call (fun _ => (by decide : CallKind.write ∈ vectorCalls false))
    (fun _ => speEffects false))

theorem loadVector_effects (size : VectorTransferSize) (rt : Fin 32) (address : BitVec 64)
    (acc : AccessDescriptor) : VectorEffects true (loadVector size rt address acc) := by
  have z : Loc.z rt ∈ vectorWrites true := by simp [vectorWrites]
  have write (v : BitVec size.bits) : VectorEffects true (SimdReg.writeV rt fun _ => v) :=
    SimdReg.writeV_effects _ _ z (by decide : 514 ∈ vectorChoices true)
  have sample := speEffects true
  refine .call (fun _ => (by decide : CallKind.read ∈ vectorCalls true)) (fun v => ?_)
  exact ⟨Prog.thenProg_writes (write v).writes sample.writes, Prog.thenProg_calls (write v).calls
      sample.calls,
    Prog.thenProg_choiceSites (write v).choices sample.choices⟩


end IsaWitness.Std.LdstKit
