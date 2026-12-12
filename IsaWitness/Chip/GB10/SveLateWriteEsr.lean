/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveNextStoreEsr
import all IsaWitness.Chip.GB10.SveLateMapping
import all IsaWitness.Chip.GB10.SveWriteWalk
import all IsaWitness.Chip.GB10.SveWordImage
public import IsaWitness.Chip.GB10.SveNextStoreTerminal
public import IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.CntbRegistryInv
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.SveCrossFaultSat
import all IsaWitness.Chip.GB10.WBMapSat
import all IsaWitness.Chip.GB10.SveCrossMapping
import all IsaWitness.Chip.GB10.SveStoreMapping
import all IsaWitness.Chip.GB10.SveStoreFaultSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
import all IsaWitness.Std.Cycle.Proof.Sve.S3BytePremises
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Arch.Memory.Defs.StoreStmt
import all IsaWitness.Std.Kit.Translate.Internal.View
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Arch.Fetch.FetchReadAgree
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome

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

/-- On the sparse store image, the second active byte faults at 4096.
The direction in the ESR is the write flag of its own translation. -/
private theorem sve_late_write_esr {s : State} {acc : AccessDescriptor}
    (cfg : ∀ va, cfgAt s va = cfgAt CntbRegistry.start va)
    (wb : WBMap s) (image : s.mem = (SveWordExample.st 0xe400e000#32).mem)
    (ha : s.regs.PSTATE.nRW = 0#1) (ram : DataMemoryBacked s) (mem : MemPremises s)
    (hI : ExecInvW [] s s) (hq : SveByteWriteQ s 1 acc)
    (addr : Int → BitVec 64) (a0 : addr 0 = 4094#64) (a2 : addr 2 = 4096#64)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    ∃ t, (Forms.Sve.Bytes.store 0x25#16 0xab#128 8 16 addr acc).run s =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      ((Release.Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24 ∧
      (Release.Boundary.entryEsr t).getLsbD 6 = true ∧
      ∃ cut ad before,
        AArch64_TranslateAddress 4096#64 acc true 1 cut = .ok ad before ∧ IsFault ad = true ∧
        AArch64_Abort 4096#64 ad.fault before = .error (.User (.Error_ExceptionTaken ())) t ∧
        (Release.Boundary.entryEsr t).getLsbD 6 = ad.fault.write := by
  have base (va : BitVec 64) := (cfg va).trans (CntbRegistry.same_cfg va)
  have regime : wCfg.regime = .Regime_EL20 :=
    Option.some.inj ((Translate.Proof.cfgAt_facts cfg_eq).choose_spec.regime.symm.trans host_sve)
  have host := (Translate.Proof.cfgAt_facts ((base _).trans cfg_eq)).choose_spec.regime.trans
    (congrArg some regime)
  have c0 : cfgAt s 4094#64 = some wCfg :=
    (base _).trans ((UserView.cfgAt_sameVARange s1 4094#64 0#64 (by decide)).trans cfg_eq)
  have initial : memOf s = memOf (SveWordExample.st 0xe400e000#32) := by unfold memOf; rw [image]
  obtain ⟨u, ok, put⟩ := first_store (pa := 0x20ffe) ram mem hI hq c0 (by rw [initial]; exact SveLate.wrMapped) 0xab#8
  obtain ⟨inv, _, _⟩ := write_step witFp ha ram mem host wb hq hI ok
  have regs : u.regs = s.regs := inv.2
  have c2 : cfgAt u 4096#64 = some wCfg :=
    (inv.1.1.2.2.2.2.1 4096#64).trans ((base _).trans
      ((UserView.cfgAt_sameVARange s1 4096#64 0#64 (by decide)).trans cfg_eq))
  have after : memOf u = fun a => if a == 0x20ffe then 0xab#8 else memOf s a := by
    funext a
    unfold memOf
    rw [put, Std.ExtHashMap.getD_insert]
    simp only [beq_iff_eq, eq_comm (a := a)]
  obtain ⟨t,bad,ec,bit,cut,ad,before,_,translated,fault,taken,dir⟩ := sve_next_store_esr ram mem ha inv
    (write_fixed hI hq u) c2 (by rw [after,initial]; exact SveLate.wrWalkMissing)
    0#8 (by rw [after,initial]; exact SveLate.wrMissing)
    (Decode.cycleExecReady_sameRegs regs phase) (by rw [regs]; exact latch)
    (by rw [regs]; exact matched)
  refine ⟨t,?_,ec,bit,cut,ad,before,translated,fault,taken,dir⟩
  rw [← a0] at ok
  rw [← a2] at bad
  apply (store_fault ..).mpr
  exact ⟨[0], 2, [5], u, by decide, .cons ok (.nil _), bad⟩

end IsaWitness.Chip.GB10
