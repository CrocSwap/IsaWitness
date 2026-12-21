/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.CutUniqueV3
import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.CutComposeV3
public import IsaWitness.ModelIface.Step.Export.UserDataTrace

/-! # User L2 (A25) Empty fault cuts and uniqueness after a completed prefix. -/

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Leak IsaWitness.Std.Translate
namespace IsaWitness.Release.Export.UserCut
set_option autoImplicit false

variable {s u t : State} {L K : List (Bool × BitVec 64 × Nat)}
  {W V : List (BitVec 64 × BitVec 8)}

/-- The order equation rules out even an unobservable stale write at a zero cut. -/
theorem faultEmptyPrefix (h : MemFaultCutV3 s t K 0 V) :
    EventsPrefix s t ∧ V = [] ∧ runBytesV3 s t = [] ∧
    ∀ q : BitVec 64, q.toNat < 2 ^ 55 → ∀ b,
      el0ReadByte? t q = some b → el0ReadByte? s q = some b := by
  have empty : V = [] := by simpa [writeVAs] using h.1.order
  subst V
  refine ⟨h.1.events, rfl, ?_, fun q hq b hb => h.1.frame q hq b hb⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro b
  simp [h.2 b]

/-- A nonmemory prefix contributes no accesses. At the PC and every other readable
low address the original byte is still visible after a zero-length fault. -/
theorem quietPrefixFault (done : MemFaultCutV3 s u [] 0 W)
    (fault : MemFaultCutV3 u t K 0 V) (pc : BitVec 64) (lo : pc.toNat < 2 ^ 55) :
    MemFaultCutV3 s t K 0 [] ∧ W ++ V = [] ∧ runBytesV3 s t = [] ∧
    ∀ b, el0ReadByte? t pc = some b → el0ReadByte? s pc = some b := by
  have both : MemFaultCutV3 s t K 0 (W ++ V) := IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.CutComposeV3.after_done done fault
  obtain ⟨_, empty, bytes, frame⟩ := faultEmptyPrefix both
  exact ⟨empty ▸ both, empty, bytes, frame pc lo⟩

/-- A completed prefix fixes the cut, regardless of the failing call's access list. -/
theorem prefixFaultUnique (done : MemFaultCutV3 s u L (accBytes L).length W)
    (fault : MemFaultCutV3 u t K 0 V) (nd : (accBytes (L ++ K)).Nodup) :
    MemFaultCutV3 s t (L ++ K) (accBytes L).length W ∧
    ∀ n ws, MemFaultCutV3 s t (L ++ K) n ws → n = (accBytes L).length := by
  have empty := (faultEmptyPrefix fault).2.1
  have both : MemFaultCutV3 s t (L ++ K) (accBytes L).length W := by
    simpa only [Nat.add_zero, empty, List.append_nil] using IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.CutComposeV3.after_done done fault
  exact ⟨both, fun _ _ other => IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.CutUniqueV3.cut_unique nd other both⟩

end IsaWitness.Release.Export.UserCut
