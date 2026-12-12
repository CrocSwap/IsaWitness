/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTranslateEsr
public import IsaWitness.Chip.GB10.SveWalkFaultWrite
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
public import IsaWitness.Chip.GB10.SveAbortTerminal
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteCalls
import all IsaWitness.Chip.GB10.SveStoreFaultSat
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
import all IsaWitness.Chip.GB10.SveStoreMapping
import all IsaWitness.Chip.GB10.SveCrossMapping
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
open IsaWitness.Std.UserView IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open IsaWitness.Std.Leak.Sve IsaWitness.Std.Forms.Sve.Bytes

variable {s u : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Translate.Cfg}

private theorem esr_access_write (h : SveByteWriteQ u 1 acc) :
    accessOf acc true = wrAccess := by
  obtain ⟨_, k, hw, hr, _⟩ := h
  unfold accessOf
  rw [k, hw, hr]
  rfl

public theorem sve_next_store_esr (ram : DataMemoryBacked s) (mem : MemPremises s)
    (ha : s.regs.PSTATE.nRW = 0#1) (inv : ExecInvW [] s u) (hq : SveByteWriteQ u 1 acc)
    (hc : cfgAt u va = some c) (walk : ∃ k l, (c.walkFrom (memOf u) va 4 c.startLevel c.tableBase0 {}).2 = .error (k, l)) (v : BitVec 8)
    (bad : (translate c (memOf u) {fetch := false, read := false, write := true, aligned := true} va).alts.all
      (fun a => match a.outcome, a.update with | .fault .., none => true | _, _ => false) = true)
    (phase : CycleExecReady u) (latch : ThisInstrA64 u.regs) (matched : MatchesChipFull gb10 u.regs) :
    ∃ t, Mem_set va 1 acc v u = .error (.User (.Error_ExceptionTaken ())) t ∧
      ((Release.Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24 ∧
      (Release.Boundary.entryEsr t).getLsbD 6 = true ∧
      ∃ cut ad before, Translate.Proof.Frame u cut ∧
        AArch64_TranslateAddress va acc true 1 cut = .ok ad before ∧ IsFault ad = true ∧
        AArch64_Abort va ad.fault before = .error (.User (.Error_ExceptionTaken ())) t ∧
        (Release.Boundary.entryEsr t).getLsbD 6 = ad.fault.write := by
  obtain ⟨c', sc⟩ := sveByteWriteQ_scope ram inv hq va
  have eq := Option.some.inj (sc.cfg.symm.trans hc)
  subst c'
  have al : accessOf acc (IsAligned__1 va (↑(1 : Nat))) = wrAccess := by
    rw [isAligned1_of va 1 (by decide) (Nat.mod_one _), esr_access_write hq]
  change (translate c (memOf u) wrAccess va).alts.all _ = true at bad
  rw [← al] at bad
  have faults : ∀ alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va (↑(1 : Nat)))) va).alts,
      (∃ k l, alt.outcome = .fault k l) ∧ alt.update = none := by
    intro alt hal
    have h := List.all_eq_true.mp bad alt hal
    cases he : alt.outcome <;> cases hu : alt.update <;> rw [he, hu] at h <;>
      first | cases h; done | exact ⟨⟨_, _, rfl⟩, rfl⟩
  obtain ⟨_, k, hw, hr, hat, hrc, hex, aq, ap, rl, _⟩ := hq
  have data : StoreAccV2 acc := ⟨.inr (.inr k), hw, hr, hex, hat, aq, ap, rl, hrc⟩
  have little := bigEndian_false_of_execInvW ram inv _ (dataKind_notNV2 data.gpr)

  have aligned := isAligned1_of va 1 (by decide) (Nat.mod_one _)
  rw [aligned] at faults
  let terminal := fun t : State =>
    ((Release.Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24 ∧
    (Release.Boundary.entryEsr t).getLsbD 6 = true ∧
    ∃ cut ad before, Translate.Proof.Frame u cut ∧
      AArch64_TranslateAddress va acc true 1 cut = .ok ad before ∧ IsFault ad = true ∧
      AArch64_Abort va ad.fault before = .error (.User (.Error_ExceptionTaken ())) t ∧
      (Release.Boundary.entryEsr t).getLsbD 6 = ad.fault.write
  have tr := sve_translate_esr sc k hat (fun a h => (faults a h).1)
    (fun _ frame _ _ ran => sve_walk_fault_write sc frame (.inr walk) ran) phase latch matched
  rw [Mem_set.eq_def, Sail.BitVec.castWidth_eq]
  apply Translate.Proof.memSet2_data_quantity_fault_taken_with_terminalV2
    (terminal := terminal) (n := 1) sc data (memPremises_of_execInvW ram inv mem)
    (by rw [k]; rfl) v false (.inl rfl) (byte_inQuantity va) little
  intro cut frame
  obtain ⟨ad,before,ran,fault,t,taken,ec,bit⟩ := tr cut frame
  have dir := sve_walk_fault_write sc frame (.inr walk) ran
  refine ⟨ad,before,?_,fault,t,taken,ec,?_,cut,ad,before,frame,ran,fault,taken,bit.trans dir.symm⟩
  · simp only [Bool.false_eq_true,ite_false,aligned]
    exact ran
  · rw [bit,hr,hw]; rfl

end IsaWitness.Chip.GB10
