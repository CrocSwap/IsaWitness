/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.P.AccessPath
import IsaWitness.ModelIface.Core.Export.ModelFacts

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.BtiStep
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1
set_option autoImplicit false

theorem gateCases (p : Prog) (invalid bti : Bool) (s : State)
    (matched : MatchesChipFull gb10 s.regs) :
    let r := (gate bti (EodCases.eodW bti (if invalid then undefinedBody else p))).run s
    (invalid = false ∧ r = p.run s) ∨
    r = .error (.User (.Error_Undefined ())) s ∨
    (btiFault s = true ∧ r = AArch64_BranchTargetException (pcBits s) s) := by
  have on : enabled s.regs = true := by simp [enabled, gb10_sve matched]
  dsimp only
  simp only [gate, SimdAccess.testRegs, run_test, on, ite_true, EodCases.eodW]
  split
  · rw [run_test]
    split
    · rename_i fault
      refine .inr (.inr ⟨fault, ?_⟩)
      obtain ⟨e, u, eq⟩ :=
        (IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts.ae_bte (pcBits s)).err s
      unfold EodCases.bteCall
      rw [run_call]
      have err : (Call.exc (.branchTargetException (pcBits s))).run s = .error e u := eq
      rw [err, eq]
    · cases invalid
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (.inl (run_raise (fun _ => .Error_Undefined ()) s))
  · cases invalid
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inl (run_raise (fun _ => .Error_Undefined ()) s))

theorem gb10VectorLengths {r : Regs} (matched : MatchesChipFull gb10 r) :
    ImplementationParametersWellFormed r := by
  have off := gb10_noSME matched
  obtain ⟨i, features, params⟩ := matched
  have fa := features.2.2 .FEAT_SME_FA64 false (by
    change (core i).implemented _ = _
    unfold core
    split <;> rfl)
  have len := params.1 128 (by
    change (core i).microarchitecture.maxSveVectorBits = _
    unfold core
    split <;> rfl)
  refine ⟨?_, fun on => by rw [off] at on; cases on⟩
  simp only [maximumNonStreamingVectorLength, fa, Bool.false_eq_true, ite_false, len]
  exact List.Mem.head _

end IsaWitness.Std.SveV1
