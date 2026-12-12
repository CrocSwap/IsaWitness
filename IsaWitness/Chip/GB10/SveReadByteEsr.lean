/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTranslateEsr
public import IsaWitness.Chip.GB10.SveWalkFaultWrite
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

public theorem sve_read_byte_esr (ram : DataMemoryBacked s) (mem : MemPremises s)
    (inv : ExecInvW [] s u) (hq : SveByteReadQ u 1 acc)
    (hc : cfgAt u va = some c)
    (bad : (translate c (memOf u) Mem.Store.readAccess va).alts.all
      (fun a => match a.outcome, a.update with | .fault .., none => true | _, _ => false) = true)
    (walk : ∃ k l, (c.walkFrom (memOf u) va 4 c.startLevel c.tableBase0 {}).2 = .error (k,l))
    (phase : CycleExecReady u) (latch : ThisInstrA64 u.regs) (matched : MatchesChipFull gb10 u.regs)
    (t : State) (ran : Mem_read va 1 acc u = .error (.User (.Error_ExceptionTaken ())) t) :
    ((Release.Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24 ∧
    (Release.Boundary.entryEsr t).getLsbD 6 = false := by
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
  have align : IsAligned__1 va 1 = true := Mem.Store.isAligned1_of va 1 (by decide) (Nat.mod_one _)
  change ∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va 1)) va).alts, _ at faults
  rw [align] at faults
  have report := sve_translate_esr sc k hat (fun a h => (faults a h).1)
    (fun _ frame _ _ execEq => sve_walk_fault_write sc frame (.inr walk) execEq) phase latch matched
  rw [hw,Bool.and_false] at report
  obtain ⟨z,execEq,esr⟩ := memRead_quantity_fault_taken_with_terminal
    (terminal := fun z => ((Release.Boundary.entryEsr z).toNat >>> 26) % 64 = 0x24 ∧
      (Release.Boundary.entryEsr z).getLsbD 6 = false)
    (memPremises_of_execInvW ram inv mem) (.inl rfl) (by rw [k]; rfl)
    (readAlignmentGuard_of_unorderedV2 sc data (memPremises_of_execInvW ram inv mem) ord)
    (byte_inQuantity va) (by rw [show IsAligned__1 va (↑(1 : Nat)) = true from align]; exact report)
  cases ran.symm.trans execEq
  exact esr

end IsaWitness.Chip.GB10
