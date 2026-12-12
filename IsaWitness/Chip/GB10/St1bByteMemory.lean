/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteFaultWalk
import all IsaWitness.Std.Cycle.Proof.Sve.S3BytePremises
import all IsaWitness.Std.Cycle.Proof.S3GapReadArgs
import all IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3TypedSingleBytes
public import IsaWitness.Chip.GB10.SveDataAbortMemory
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
import all IsaWitness.Std.Arch.Memory.Defs.StoreStmt
import all IsaWitness.Std.Kit.Translate.Internal.View
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.UserView IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The failing byte contributes only a translation update from a faulting
alternative. The entry itself preserves the updated memory and tags. -/
@[expose] public def St1bFaultMemory (va : BitVec 64) (acc : AccessDescriptor) (u t : State) : Prop :=
  ∃ c, cfgAt u va = some c ∧
    ∃ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va 1)) va).alts,
      (∃ kind level, alt.outcome = .fault kind level) ∧
      t.mem = applyUpdate c.ee u.mem alt.update ∧ t.tags = u.tags

public theorem st1b_byte_memory {sX u t : State} {va : BitVec 64}
    {acc : AccessDescriptor} {e : Sail.Error exception} {v : BitVec 8}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX)
    (hI : ExecInvW [] sX u) (hQ : SveByteWriteQ u 1 acc)
    (latch : ThisInstrA64 u.regs) (matched : MatchesChipFull gb10 u.regs)
    (err : Mem_set va 1 acc v u = .error e t) :
    e = .User (.Error_ExceptionTaken ()) ∧ St1bFaultMemory va acc u t := by
  obtain ⟨c, scope⟩ := sveByteWriteQ_scope hB hI hQ va
  have hTy := hQ.2.1
  have width : (1 : Nat) = 1 ∨ (1 : Nat) = 2 ∨ (1 : Nat) = 4 ∨ (1 : Nat) = 8 ∨ (1 : Nat) = 16 := Or.inl hQ.1
  have quantity : Mem.Store.inQuantity16 va (1 : Nat) := byte_inQuantity va
  have noHalves : (acc.acctype == .AccessType_ASIMD && (1 : Nat) == 16 && IsAligned__1 va 8) = false := by simp
  have memory := memPremises_of_execInvW hB hI hM
  have hk : DataKind acc.acctype := .inr (.inr hTy)
  have little := bigEndian_false_of_execInvW hB hI _ (dataKind_notNV2 hk)
  obtain ⟨_, _, hw, hr, hat, hrc, hex, aq, ap, rl, _⟩ := hQ
  have store : Mem.Store.StoreAccV2 acc := ⟨hk, hw, hr, hex, hat, aq, ap, rl, hrc⟩
  have backed := quantityBacked_of_execInvW hB hI scope.cfg
    (dataKind_accessOf_fetch (IsAligned__1 va (1 : Nat)) hk) width quantity
  have notFetch : ∀ al, (Translate.accessOf acc al).fetch = false := by
    intro al
    unfold Translate.accessOf
    rcases store.gpr with kind | kind | kind <;> rw [kind] <;> rfl
  rcases Translate.Proof.dataTranslation_cases c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va (1 : Nat))) va
    (notFetch _) with ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have chunks : ∀ selected ∈ (Translate.translate c (Translate.memOf u)
        (Translate.accessOf acc (IsAligned__1 va (1 : Nat))) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < (1 : Nat), Translate.isMMIO (pa + i) = false) ∧ pa + (1 : Nat) ≤ 2 ^ 56 := by
      intro selected hmemAlt
      rw [singleton, List.mem_singleton] at hmemAlt
      subst selected
      exact ⟨pa, attrs, ng, gp, outcome,
        (backed alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome).1, (backed alt (by rw [singleton]; simp) pa attrs ng gp outcome).2.1⟩
    have aligned : Mem.Store.isAligned va (1 : Nat) = true := Mem.Store.isAligned_one _
    have al : IsAligned__1 va (1 : Nat) = true := Mem.Store.isAligned1_of va 1 (by decide) (Nat.mod_one _)
    obtain ⟨⟨⟩, final, completed, _⟩ := Mem.Store.memSet2_alignedTransfer_runV2 false false v
      scope store.gpr store.plain.2.1 memory width aligned quantity (by simp) little
      (by simpa only [al] using chunks) noHalves
    rw [Mem_set.eq_def, Sail.BitVec.castWidth_eq, completed] at err
    cases err
  · let terminal := St1bFaultMemory va acc u
    have entry : Translate.Proof.DataAbortEntryMem terminal u va acc c (IsAligned__1 va 1) := by
      intro fault before shape access regs update tags
      obtain ⟨z,ran,h⟩ := gb10_dataAbort_memory va fault before (Decode.cycleExecReady_sameRegs regs hI.1.1.1)
        shape (by rw [access,hTy]; rfl) (regs.symm ▸ latch) (regs.symm ▸ matched)
      obtain ⟨alt,mem,upd⟩ := update
      exact ⟨z,ran,c,scope.cfg,alt,mem,faults alt mem,h.1.trans upd,h.2.trans tags⟩
    have tr := translateData_fault_taken_memV2 (n := 1) scope store.gpr _ faults entry
    obtain ⟨z,ran,ready⟩ := memSet2_data_quantity_fault_taken_with_terminalV2
      (terminal := terminal) (n := 1) scope store memory noHalves v false width quantity little tr
    rw [Mem_set.eq_def, Sail.BitVec.castWidth_eq, ran] at err
    cases err
    exact ⟨rfl,ready⟩

end IsaWitness.Chip.GB10
