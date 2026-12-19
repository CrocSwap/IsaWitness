/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.RegisterProjection
public import IsaWitness.Cycle.Proof.S3V2.StraddleWriteP
public import IsaWitness.Cycle.Proof.S3V2.WriteV2Base
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.LoadSingle

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.Std.Mem.Store IsaWitness.Std.Regime
open IsaWitness.Std.Translate IsaWitness.Cycle.Proof.User.Faults
namespace IsaWitness.Cycle.Proof.User.SingleAgreement
set_option autoImplicit false
variable
  [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
  [hSPr : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
  [hSU : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
  [hSec : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [hMH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [hSS : IsaWitness.ModelIface.Step.S3Straddle.Facts]
  [hWP : IsaWitness.ModelIface.Step.S3WriteP.Facts]
  [hDA : IsaWitness.ModelIface.Step.S3DataAbort.Facts]
  [hLS : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.LoadSingle.Facts]

variable {W : Footprint} {sX s : State} {va : BitVec 64} {n : Nat}
  {acc : AccessDescriptor} {c : Cfg}

omit hTF hSPr hSU hSec hMH hSS hWP in
theorem readSingle_agreement (h : ExecInvP W sX s)
    (scope : InScope s va acc c) (aligned pair : Bool)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (pairSize : pair = true → n = 8 ∨ n = 16) (q : inQuantity16 va n)
    (memory : MemPremises s) (data : DataLoadAcc acc)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → aligned = true)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧
      pa + n ≤ 2 ^ 56 ∧ ∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome) :
    ∃ v t, AArch64_MemSingle_read__1 va n acc aligned pair s = .ok v t ∧
      ExecInvP W sX t ∧ projRegs t = projRegs sX := by
  obtain ⟨v, t, ok, post⟩ :=
    hLS.readSingleChunk_run aligned pair scope data memory width pairSize q backed ordered
  have cfg := (h.1.1.1.2.2.2.2.1 va).symm.trans scope.cfg
  have ti := takenInv_readPost' h.1.1.1.2.2.2.2.2 cfg post
  obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := post
  have hi : ExecInvP W sX t :=
    ⟨execInvW_of_sameRegs_takenInv' h.1 regs ti, by rw [regs]; exact h.2⟩
  exact ⟨v, t, ok, hi, projRegs_of_execInvP hi⟩

omit hLS in
theorem writeSingle_agreement (h : ExecInvP W sX s)
    (scope : InScope s va acc c) (aligned : Bool) (v : BitVec (n * 8))
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (q : inQuantity16 va n) (memory : MemPremises s) (data : StoreAcc acc)
    (ram : DataMemoryBacked sX)
    (good : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧
        pa + n ≤ 2 ^ 56) :
    ∃ t, AArch64_MemSingle_set__1 va n acc aligned false v s = .ok () t ∧
      ExecInvP W sX t ∧ projRegs t = projRegs sX := by
  obtain ⟨_, t, ok, post⟩ :=
    hSPr.storeSingle_run aligned v scope data memory.lse2 memory.noMTE2 width q good
  have cfg := (h.1.1.1.2.2.2.2.1 va).symm.trans scope.cfg
  have nf : (accessOf acc aligned).fetch = false := by
    unfold accessOf
    rcases data.gpr with e | e <;> rw [e] <;> rfl
  have copy := post
  obtain ⟨_, _, _, _, _, _, _, regs, _, _, _, _, _, _, tags⟩ := copy
  have ti := takenInv_storePost' ram h.1.1.1.2.2.2.2.2 cfg nf data.write
    (fun _ mem _ _ _ _ outcome => page_of_quantity' width q mem outcome) post tags
  have hi : ExecInvP W sX t :=
    ⟨execInvW_of_sameRegs_takenInv' h.1 regs ti, by rw [regs]; exact h.2⟩
  exact ⟨t, ok, hi, projRegs_of_execInvP hi⟩

end IsaWitness.Cycle.Proof.User.SingleAgreement
