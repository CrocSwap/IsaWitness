/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Instruction.Atomic.AtomicCasAligned
public import IsaWitness.Release.Instruction.Atomic.Synthetic.Run
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3WriteP
import IsaWitness.Release.Export.SveV1.Step

public section
namespace IsaWitness.Release.Export.InstructionFacts.Instruction.Atomic
open IsaWitness.ModelIface
open ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Release.Instruction.Atomic IsaWitness.Release.Instruction.Atomic.Synthetic
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

export _root_.IsaWitness.Release.Instruction.Atomic (atomic_aligned_frame atomic_mismatch_frame)

open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint ReadPAInjOn)

private theorem initial : ExecInvW [] st st :=
  ⟨⟨entry, fun k _ => UserView.LocAlg.copy_self k _⟩, rfl⟩

theorem alignedCompare :
    ∃ _ : ModelFacts.ForArch,
      Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts ∧
      Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts ∧
      Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts ∧
      Arch.ArchFacts.Translate.Internal.WpDet.Facts ∧
      Arch.ArchFacts.Translate.Internal.L2.Loop.Facts ∧
      Arch.ArchFacts.Translate.Internal.L2.Pre.Facts ∧
      Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts ∧
      Arch.ArchFacts.Translate.Internal.L2.Igp.Facts ∧
      Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts ∧
      Arch.ArchFacts.Translate.Internal.L2.Tail.Facts ∧
      Arch.ArchFacts.Fetch.FetchTransport.Facts ∧
      Arch.ArchFacts.Fetch.FetchControl.Facts ∧
      Arch.ArchFacts.Fetch.FetchWord.Facts ∧
      ModelFacts.Add.PairReads.Facts ∧
      Arch.S3Straddle.Facts ∧
      Arch.ArchFacts.Memory.Internal.StorePair.Facts ∧
      Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts ∧
      Step.StepFacts ∧
      Arch.ArchFacts.Translate.Internal.PropsWalk.Facts ∧
      Arch.ArchFacts.Translate.Internal.Facts.Facts ∧
      Arch.ArchFacts.Memory.Internal.StoreProof.Facts ∧
      ModelFacts.Kit.Memory.Internal.Security.Facts ∧
      Step.S3MemHelpers.Facts ∧
      Step.S3Straddle.Facts ∧
      Step.S3WriteP.Facts ∧
      Arch.ArchFacts.Memory.Internal.StoreLocal.Facts ∧
      ∃ (n : Nat) (va : BitVec 64) (acc : AccessDescriptor) (s t sX : State)
          (cmp op old : BitVec (8*n)) (c : Translate.Cfg) (W : Footprint),
        ExecInvW W sX s ∧ cfgAt s va = some c ∧ Atomic.AtomicAcc acc ∧
        DataMemoryBacked s ∧ ReadDescDisjoint sX ∧
        ReadPAInjOn sX (fun y => y.toNat ∈ (List.range n).map (va.toNat + ·)) ∧
        (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧
        IsAligned__1 va (n : Int) = true ∧ va.toNat + n ≤ 2^55 ∧
        (∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
          ∃ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp ∧
            Atomic.DataChunk (applyUpdate c.ee s.mem alt.update) pa n) ∧
        Atomic.AtomicPost c va acc cmp op s old t := by
  haveI := SveV1.stepSupplier
  obtain ⟨t, _, post⟩ := failedCompare
  obtain ⟨_, sep, ram, inj, _, rfl⟩ := readablePage
  refine ⟨inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, 1, 0#64, mappedCas, st, t, st, 1#8, 2#8, 0#8, _, [],
    initial, scope.cfg, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ram, sep,
    fun x _ => inj x trivial, .inl rfl, by decide +kernel, by decide, chunks, post⟩

theorem mismatchCompare :
    ∃ _ : ModelFacts.ForArch,
      Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts ∧
      Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts ∧
      Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts ∧
      Arch.ArchFacts.Translate.Internal.WpDet.Facts ∧
      Arch.ArchFacts.Translate.Internal.L2.Loop.Facts ∧
      Arch.ArchFacts.Translate.Internal.L2.Pre.Facts ∧
      Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts ∧
      Arch.ArchFacts.Translate.Internal.L2.Igp.Facts ∧
      Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts ∧
      Arch.ArchFacts.Translate.Internal.L2.Tail.Facts ∧
      Arch.ArchFacts.Fetch.FetchTransport.Facts ∧
      Arch.ArchFacts.Fetch.FetchControl.Facts ∧
      Arch.ArchFacts.Fetch.FetchWord.Facts ∧
      ModelFacts.Add.PairReads.Facts ∧
      Arch.S3Straddle.Facts ∧
      Arch.ArchFacts.Memory.Internal.StorePair.Facts ∧
      Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts ∧
      Step.StepFacts ∧
      Arch.ArchFacts.Translate.Internal.PropsWalk.Facts ∧
      Arch.ArchFacts.Translate.Internal.Facts.Facts ∧
      Arch.ArchFacts.Memory.Internal.StoreProof.Facts ∧
      ModelFacts.Kit.Memory.Internal.Security.Facts ∧
      Step.S3MemHelpers.Facts ∧
      Step.S3Straddle.Facts ∧
      Step.S3WriteP.Facts ∧
      Arch.ArchFacts.Memory.Internal.StoreLocal.Facts ∧
      ∃ (n : Nat) (va : BitVec 64) (acc : AccessDescriptor) (s t sX : State)
          (cmp op old : BitVec (8*n)) (c : Translate.Cfg) (W : Footprint),
        ExecInvW W sX s ∧ cfgAt s va = some c ∧ Atomic.AtomicAcc acc ∧
        ReadDescDisjoint sX ∧ Atomic.AtomicPost c va acc cmp op s old t ∧
        (Atomic.result acc.modop old cmp op).1 = true ∧
        ∃ q : BitVec 64, q.toNat < 2^55 ∧ ∃ b, el0ReadByte? t q = some b := by
  haveI := SveV1.stepSupplier
  obtain ⟨t, _, post⟩ := failedCompare
  obtain ⟨_, sep, ram, inj, _, rfl⟩ := readablePage
  refine ⟨inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, 1, 0#64, mappedCas, st, t, st, 1#8, 2#8, 0#8, _, [],
    initial, scope.cfg, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, sep, post, by decide +kernel,
    0#64, by decide, 0#8, ?_⟩
  obtain ⟨alt, ha, _, _, _, _, _, _, hm, hr, _⟩ := post
  have memEq : t.mem = st.mem := by
    rw [(Synthetic.leaf ha).2, ite_eq_left (by decide +kernel)] at hm
    exact hm
  have cfgEq := Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only st t 0#64 hr
  have seen : el0ReadByte? st 0#64 = some 0#8 := by
    rw [el0ReadByte_of_pa sep readable_mapping (by decide), Synthetic.lookup,
      ite_eq_left ((in_ram _).mpr (by decide))]
    rfl
  unfold el0ReadByte? memOf at seen ⊢
  rw [cfgEq, memEq]
  exact seen

end IsaWitness.Release.Export.InstructionFacts.Instruction.Atomic
