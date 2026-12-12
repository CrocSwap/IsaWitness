/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Ptrue.Generate
import IsaWitness.Std.Forms.Sve.Ptrue.Count
import all IsaWitness.Std.Forms.Sve.Ptrue.FinishDefs
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Kit.ReadyBtiStep

public section
namespace IsaWitness.Std.Forms.Sve.Ptrue
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess SimdLength
set_option autoImplicit false

private theorem sizes (vl width : Nat)
    (valid : ValidImplementedVectorLength (vl : Int)) (hw : width ∈ [8,16,32,64]) :
    (Sail.Int.toNatChecked (Int.ediv vl 8) : Int) = Int.ediv (Sail.Int.toNatChecked (vl : Int)) 8 ∧
    Sail.Int.toNatChecked (Int.ediv vl width) * Sail.Int.toNatChecked (Int.ediv width 8) ≤
      Sail.Int.toNatChecked (Int.ediv vl 8) := by
  have h : vl ∈ [128,256,512,1024,2048] := by
    simp [ValidImplementedVectorLength] at valid ⊢
    omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h hw
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    rcases hw with rfl | rfl | rfl | rfl <;> decide

theorem finish_run (pd : Fin 16) (vl width : Nat) (pat : BitVec 5) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (len : lengthAt s.regs = vl)
    (hw : width ∈ [8,16,32,64]) :
    (DecodePredCount pat width >>= modelGenerate pd (Sail.Int.toNatChecked (Int.ediv vl 8))
      (Sail.Int.toNatChecked (Int.ediv vl width)) (Sail.Int.toNatChecked (Int.ediv width 8))) s =
    (finish pd vl width pat).run s := by
  have valid : ValidImplementedVectorLength (lengthAt s.regs) := roundedLength_valid _ _
  obtain ⟨size, bound⟩ := sizes vl width (len ▸ valid) hw
  have widthOK : (width : Int) ∈ [8,16,32,64] := by
    simp at hw ⊢
    omega
  have cnt := decodePredCount_run s cfg pat width widthOK
  rw [len] at cnt
  let t := bumpState 1743 (BtiStep.bumpsState (lengthSites (streaming s.regs) s.regs) s)
  have same : t.regs = s.regs := BtiStep.bumpsState_regs _ _
  have ready : ReadyBtiStep.ExecutionConfig t.regs := same.symm ▸ cfg
  have gen := generate_run pd _ _ _ (Cntb.elements (Int.ediv vl width) pat) t ready
    (by rw [same, len]; exact size) bound
  cases hs : streaming s.regs <;>
    simp only [finish, testRegs, Prog.run_test, cnt, hs, Bool.false_eq_true, ite_false, ite_true,
      lengthSetup_run, Prog.run_bump, bind, EStateM.bind] <;>
    simpa only [t, hs] using! gen

end IsaWitness.Std.Forms.Sve.Ptrue
end
