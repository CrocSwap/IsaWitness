/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.StoreProof
public import IsaWitness.Release.Instruction.Atomic.AtomicLaneZero
public import IsaWitness.Release.Instruction.Atomic.AtomicSuccessFrame
public import IsaWitness.Cycle.Export.UserAtomicStore

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.Std.Mem.Store
open IsaWitness.Cycle.Proof.User.Translation (ReadPAInjOn ReadDescDisjoint
  before_data okResult_some)
namespace IsaWitness.Release.Instruction.Atomic
set_option autoImplicit false

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]

variable [hTranslateInternalL2TopAddr :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
variable [hTranslateInternalL2TopFull :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
variable [hTranslateInternalL2TopFrame :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
variable [hTranslateInternalWpDet :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
variable [hTranslateInternalL2Loop :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
variable [hTranslateInternalL2Pre :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
variable [hTranslateInternalL2AFDB :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
variable [hTranslateInternalL2Igp :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
variable [hTranslateInternalL2S1Top :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
variable [hTranslateInternalL2Tail :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
variable [hFetchFetchTransport :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
variable [hFetchFetchControl :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
variable [hFetchFetchWord :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]

variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
  [hSU : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]

theorem atomic_lanes {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {n : Nat}
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (aligned : IsAligned__1 va (n : Int) = true)
    (cfg : cfgAt s va = some c) (atom : Atomic.AtomicAcc acc)
    (alt : Alt) (ha : alt ∈ (translate c (memOf s) (accessOf acc true) va).alts)
    (pa : Nat) (a : Attrs) (g p : Bool) (ok : alt.outcome = .ok pa a g p) (i : Nat) (hi : i < n) :
    (pa + i) / 4096 = pa / 4096 ∧ el0ReadPA? s (va + BitVec.ofNat 64 i) = some (pa + i) := by
  have alB : isAligned va n = true := by
    cases h : isAligned va n
    · rw [hSU.isAligned1_false va n width h] at aligned; contradiction
    · rfl
  refine ⟨page_of_quantity' width (hSP.inQuantity16_of_aligned width alB) ha ok i hi, ?_⟩
  have zero := atomic_lane_zero cfg atom ha ok
  have al : va.toNat % n = 0 := beq_iff_eq.mp alB
  cases tr : okResult (translate c (memOf s) Release.readAccess va) with
  | none =>
    unfold Release.readAccess at tr
    simp [el0ReadPA?, cfg, tr] at zero
  | some pair =>
    obtain ⟨base, u⟩ := pair
    have eq : base = pa := by
      unfold Release.readAccess at tr
      simpa [el0ReadPA?, cfg, tr] using zero
    subst base
    obtain ⟨cfg', lane⟩ := IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.StoreProof.translateLane width s va c Release.readAccess cfg al
      pa u tr i hi
    unfold Release.readAccess at lane
    simp [el0ReadPA?, cfg', lane]

end IsaWitness.Release.Instruction.Atomic
