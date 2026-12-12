/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveDataAbortMemory
public import IsaWitness.Chip.GB10.SveAbortTrace
import all IsaWitness.Std.Cycle.Proof.Sve.S3ByteCalls
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.Cycle.Kit.Receipt.Defs.ReadAbort
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
public import IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.CntbRegistryInv
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.SveSparsePreserved
import all IsaWitness.Chip.GB10.SveCrossMapping
import all IsaWitness.Chip.GB10.SveSparseRuns
import all IsaWitness.Chip.GB10.SveCrossFaultSat
public import IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
public import IsaWitness.Chip.GB10.WBMapSat
import all IsaWitness.Chip.GB10.WBMapSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
import all IsaWitness.Std.Cycle.Proof.S3GapReadArgs
import all IsaWitness.Std.Arch.Memory.Defs.StoreStmt
import all IsaWitness.Std.Kit.Translate.Internal.View
import all IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3TypedSingleBytes
import all IsaWitness.Std.Cycle.Proof.Sve.S3BytePremises
import all IsaWitness.Std.Arch.Fetch.FetchReadAgree

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Leak
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Chip.GB10.S3StoreOkSat IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open IsaWitness.Std.Leak.Sve IsaWitness.Std.Forms.Sve.Bytes

variable {s u : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Translate.Cfg}

open IsaWitness.Std.Translate.Proof IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip

/-- A faulting load byte makes exactly one translation alternative's
memory update. Exception entry adds no physical writes. -/
@[expose] public def Ld1bFaultMemory (va : BitVec 64) (acc : AccessDescriptor) (u t : State) : Prop :=
  ∃ c, cfgAt u va = some c ∧
    ∃ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va 1)) va).alts,
      (∃ kind level, alt.outcome = .fault kind level) ∧
      t.mem = applyUpdate c.ee u.mem alt.update ∧ t.tags = u.tags

public theorem ld1b_byte_memory {W : Footprint} {sX : State} {n : Nat}
    (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX)
    (hI : ExecInvW W sX u) (hQ : SveByteReadQ u n acc)
    (latch : ThisInstrA64 u.regs) (matched : MatchesChipFull gb10 u.regs) (va : BitVec 64) :
    (∃ value final, Mem_read va n acc u = .ok value final ∧ final.regs = u.regs) ∨
    ∃ final, Mem_read va n acc u = .error (.User (.Error_ExceptionTaken ())) final ∧
      Ld1bFaultMemory va acc u final := by
  obtain ⟨c, scope⟩ := sveByteReadQ_scope hB hI hQ va
  have hTy := hQ.2.1
  have width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := Or.inl hQ.1
  have quantity : Mem.Store.inQuantity16 va n := by rw [hQ.1]; exact byte_inQuantity va
  have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by rw [hTy]; rfl
  have memory := memPremises_of_execInvW hB hI hM
  have hk : DataKind acc.acctype := .inr (.inr hTy)
  have little := bigEndian_false_of_execInvW hB hI _ (dataKind_notNV2 hk)
  have hn := hQ.1
  obtain ⟨_, _, hw, hr, hat, hrc, hex, notOrdered, _⟩ := hQ
  have dataAcc : Mem.Store.DataLoadAccV2 acc := ⟨hk, hw, hr, hex, hat, hrc⟩
  have backed := quantityBacked_of_execInvW hB hI scope.cfg
    (dataKind_accessOf_fetch (IsAligned__1 va n) hk) width quantity
  have data : (Translate.accessOf acc (IsAligned__1 va n)).fetch = false := by
    unfold Translate.accessOf
    rcases dataAcc.data with kind | kind | kind <;> rw [kind] <;> rfl
  rcases Translate.Proof.dataTranslation_cases c (Translate.memOf u) (Translate.accessOf acc (IsAligned__1 va n)) va
    data with ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have readyChunks : ∀ selected ∈ (Translate.translate c (Translate.memOf u)
        (Translate.accessOf acc (IsAligned__1 va n)) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ∀ i < n, ((Translate.applyUpdate c.ee u.mem selected.update).get? (pa + i)).isSome := by
      intro selected hmemAlt
      rw [singleton, List.mem_singleton] at hmemAlt
      subst selected
      exact ⟨pa, attrs, ng, gp, outcome,
        backed alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome⟩
    obtain ⟨value, final, completed, _, _, _, _, _, _, _, regs, _⟩ :=
      Mem.Store.memRead2_quantitySingle_runV2 false scope dataAcc memory width quantity noHalves little
        (by intro ordered; rw [notOrdered] at ordered; cases ordered) readyChunks
    refine .inl ⟨value,final,?_,regs⟩
    subst n
    change (Sail.BitVec.castWidth <$> Mem_read__2 va 1 acc false false : SailM (BitVec (1 * 8))) u = _
    simp only [Functor.map, EStateM.map, completed, Sail.BitVec.castWidth_eq]
  · have entry : DataAbortEntryMem (Ld1bFaultMemory va acc u) u va acc c
        (IsAligned__1 va n) := by
      intro fault before shape access regs update tags
      obtain ⟨z,ran,h⟩ := gb10_dataAbort_memory va fault before (Decode.cycleExecReady_sameRegs regs hI.1.1.1)
        shape (by rw [access,hTy]; rfl) (regs.symm ▸ latch) (regs.symm ▸ matched)
      obtain ⟨alt,memAlt,upd⟩ := update
      have kind := faults alt memAlt
      rw [hn] at memAlt
      exact ⟨z,ran,c,scope.cfg,alt,memAlt,kind,h.1.trans upd,h.2.trans tags⟩
    exact .inr (memRead_quantity_fault_taken_with_terminal
      (terminal := Ld1bFaultMemory va acc u) memory width noHalves
      (readAlignmentGuard_of_unorderedV2 scope dataAcc memory notOrdered) quantity
      (translateData_fault_taken_memV2 scope dataAcc.data _ faults entry))

end IsaWitness.Chip.GB10
