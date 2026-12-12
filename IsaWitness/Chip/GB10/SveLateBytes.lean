/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveLateReady
public import IsaWitness.Chip.GB10.SveStageOneEntry
public import IsaWitness.Chip.GB10.SveWordWitness
import all IsaWitness.Chip.GB10.SveWordWitness
import all IsaWitness.Chip.GB10.SveWordReceipt
import all IsaWitness.Std.Kit.Translate.Internal.View
import IsaWitness.Chip.GB10.SveReachFetch
import IsaWitness.Chip.GB10.SveFetchSuccess
import all IsaWitness.Chip.GB10.SveFetchImage
import all IsaWitness.Chip.GB10.SveWordImage
import all IsaWitness.Chip.GB10.SveWordBytes
import all IsaWitness.Chip.GB10.SveWordTranslation
import all IsaWitness.Std.Cycle.Proof.S3Prefix
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.PilotAddImm
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.UserView.Fetch.Internal.CycleAddress
import all IsaWitness.Chip.GB10.DcMappedSat
import all IsaWitness.Chip.GB10.SveWordRam
import all IsaWitness.Chip.GB10.SveWordCheck
import all IsaWitness.Chip.GB10.SveWordStart
import all IsaWitness.Std.Arch.Fetch.FetchStmt
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Chip.GB10.DcMappedStart
import all IsaWitness.Chip.GB10.CycleEventsSat
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Chip.GB10.Ld1bRegistryMemory
import all IsaWitness.Chip.GB10.CntbRegistryInv
import IsaWitness.Std.Cycle.Proof.S4Fetch
public import IsaWitness.Chip.GB10.Ld1bBrEntrySat
public import IsaWitness.Chip.GB10.SveFetchFrame
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.Ld1bBrReady
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.CntbRegistryMemory
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Kit.LoadStore.BigEndian
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Cycle.ChainWalk
import all IsaWitness.Std.Cycle.DataMemory
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Kit.SimdReg.Defs

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10
open SveWordExample IsaWitness.Chip
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The late-fault image fetches the original four instruction bytes with no
page-table update. The bytes are still present at the decoder boundary. -/
private theorem sve_late_bytes {s sF sX : State} {w : BitVec 32} {drawn : __InstrEnc × BitVec 32}
    (H : SveFetchHyp s wCfg wAcc) (reach : ReachExec s sF sX drawn w)
    (pc : s.regs._PC = 0#64) (view : fetchWord? s s.regs._PC = some w)
    (image : s.mem = (st w).mem) :
    okResult (translate wCfg (memOf s) fetchAccess 0#64) = some (0x20000, none) ∧
    Cycle.readWordLE s.mem 0x20000 = w ∧ sX.mem = s.mem ∧
    Cycle.readWordLE sX.mem 0x20000 = w := by
  have result0 : okResult (translate wCfg (memOf (st w)) fetchAccess 0#64) = some (0x20000, none) := by
    obtain ⟨ats,ng,gp,heq⟩ := fetch_ok w
    obtain ⟨a', _, _, ha', _, hfa', _, _⟩ := ifetchAcc_run acc_eq
    rw [ha'] at hfa'
    rw [← hfa']
    unfold okResult
    rw [heq]
  have eq : memOf s = memOf (st w) := by unfold memOf; rw [image]
  rw [← eq] at result0
  obtain ⟨⟨pa,u,tr,mem⟩,_⟩ := sve_stage_one_entry H reach (by rw [pc]; rfl) view
  rw [pc,result0] at tr
  cases tr
  have bytes : Cycle.readWordLE s.mem 0x20000 = w := by rw [image]; exact instruction_bytes w
  exact ⟨result0,bytes,mem,by rw [mem]; exact bytes⟩

public theorem sve_late_fetch_bytes (w : BitVec 32) (hw : w = 0xe400e000 ∨ w = 0xa400a000) :
    ∃ (s sF sX : State) (c : Translate.Cfg) (acc : AccessDescriptor) (drawn : __InstrEnc × BitVec 32),
      SveFetchHyp s c acc ∧ MatchesChipFull gb10 s.regs ∧
      fetchWord? s s.regs._PC = some w ∧ ReachExec s sF sX drawn w ∧
      s.regs._PC = 0#64 ∧
      s.regs = Ld1bRegistry.regsAt 0x25 4094 (-1) (some 0xab) CntbRegistry.start.regs ∧
      okResult (translate c (memOf s) fetchAccess 0#64) = some (0x20000, none) ∧
      Cycle.readWordLE s.mem 0x20000 = w ∧ sX.mem = s.mem ∧
      Cycle.readWordLE sX.mem 0x20000 = w := by
  obtain ⟨s,sF,sX,drawn,H,_,mt,view,reach,pc,_,init,image⟩ := SveLateExample.ready_pair w hw
  exact ⟨s,sF,sX,wCfg,wAcc,drawn,H,mt,view,reach,pc,init,sve_late_bytes H reach pc view image⟩

end IsaWitness.Chip.GB10
