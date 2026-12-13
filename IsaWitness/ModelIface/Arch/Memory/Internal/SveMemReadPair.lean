/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Defs.DataLoadAccV2
public import IsaWitness.ModelIface.Arch.Fetch.SveFetchTransport
public import IsaWitness.ModelIface.Arch.Memory.Internal.MemReadPair
import IsaWitness.ModelIface.Arch.Memory.Internal.MemReadPair
import IsaWitness.ModelIface.Arch.Memory.Defs.MemReadPair

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Mem.Store
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem unalignedDataLoadFaults_runV2 {s t : State} {acc : AccessDescriptor}
    {va : BitVec 64} {n : Int} {c : Cfg} (I : InScopeV2 s va acc c) (A : DataLoadAccV2 acc)
    (M : MemPremises s) (hr : t.regs = s.regs)
    (ho : (acc.acqsc || acc.acqpc || acc.relsc) = false) :
    Runs (AArch64_UnalignedAccessFaults acc va n) t (fun b u => b = false ∧ Frame t u) := by
  unfold AArch64_UnalignedAccessFaults
  refine Runs.bind (runs_of_runVal (alignmentEnforced_det s I.execEL0) M.noAlignCheck hr fun _
      frame => ?_)
  have noGCS : (acc.acctype == AccessType.AccessType_GCS) = false := by
    rcases A.data with h | h | h <;> rw [h] <;> rfl
  simp only [Bool.false_eq_true, ↓reduceIte, noGCS, A.plain.1, A.plain.2.1, A.plain.2.2,
    I.plain.2.2.2.1, Bool.false_or, ho]
  exact Runs.pure ⟨rfl, frame⟩

end IsaWitness.Std.Mem.Store
end
