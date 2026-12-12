/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveAbortTerminal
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

public theorem sve_next_byte_terminal (ram : DataMemoryBacked s) (mem : MemPremises s)
    (inv : ExecInvW [] s u) (hq : SveByteReadQ u 1 acc)
    (hc : cfgAt u va = some c)
    (bad : (translate c (memOf u) Mem.Store.readAccess va).alts.all
      (fun a => match a.outcome, a.update with | .fault .., none => true | _, _ => false) = true) :
    CycleExecReady u → ThisInstrA64 u.regs → MatchesChipFull gb10 u.regs →
    ∃ t, Mem_read va 1 acc u = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ BttNotReset t.regs := by
  intro phase latch matched
  obtain ⟨c', sc⟩ := sveByteReadQ_scope ram inv hq va
  have eq := Option.some.inj (sc.cfg.symm.trans hc)
  subst c'
  rw [← access_read (va := va) hq] at bad
  have faults : ∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va (↑(1 : Nat)))) va).alts,
      (∃ k l, alt.outcome = .fault k l) ∧ alt.update = none := by
    intro alt hal
    have h := List.all_eq_true.mp bad alt hal
    cases he : alt.outcome <;> cases hu : alt.update <;> rw [he, hu] at h <;>
      first | cases h; done | exact ⟨⟨_, _, rfl⟩, rfl⟩
  obtain ⟨_, k, hw, hr, hat, hrc, hex, ord, _⟩ := hq
  have data : DataLoadAccV2 acc := ⟨.inr (.inr k), hw, hr, hex, hat, hrc⟩
  have entry : DataAbortEntryMem (fun t => CycleEpilogueReady t ∧ BttNotReset t.regs) u va acc c
      (IsAligned__1 va 1) := by
    intro fault before shape access regs _ _
    exact gb10_dataAbort_terminal va fault before (Decode.cycleExecReady_sameRegs regs phase)
      shape (by rw [access,k]; rfl) (regs.symm ▸ latch) (regs.symm ▸ matched)
  exact memRead_quantity_fault_taken_with_terminal
    (terminal := fun t => CycleEpilogueReady t ∧ BttNotReset t.regs)
    (memPremises_of_execInvW ram inv mem) (.inl rfl) (by rw [k]; rfl)
    (readAlignmentGuard_of_unorderedV2 sc data (memPremises_of_execInvW ram inv mem) ord)
    (byte_inQuantity va)
    (translateData_fault_taken_memV2 sc data.data _ (fun a h => (faults a h).1) entry)

public theorem sve_load_abort (cfg : ∀ va, cfgAt s va = cfgAt CntbRegistry.start va) (hm : s.mem = CntbRegistry.start.mem)
    (_ha : s.regs.PSTATE.nRW = 0#1) (ram : DataMemoryBacked s) (mem : MemPremises s)
    (hI : ExecInvW [] s s) (hq : SveByteReadQ s 1 acc)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    ∃ t, Mem_read 4096#64 1 acc s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ BttNotReset t.regs := by
  have cfg (va : BitVec 64) : cfgAt s va = cfgAt s1 va :=
    (cfg va).trans (CntbRegistry.same_cfg va)
  have hm : s.mem = s1.mem := hm
  have c0 : cfgAt s 4096#64 = some wCfg :=
    (cfg _).trans ((UserView.cfgAt_sameVARange s1 4096#64 0#64 (by decide)).trans cfg_eq)
  have me : memOf s = memOf s1 := by unfold memOf; rw [hm]
  exact sve_next_byte_terminal ram mem hI hq c0 (by rw [me]; exact missing_clean) phase latch matched

end IsaWitness.Chip.GB10
