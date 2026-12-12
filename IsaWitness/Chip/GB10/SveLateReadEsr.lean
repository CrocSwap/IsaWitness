/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bLatePrefix
public import IsaWitness.Chip.GB10.SveReadByteEsr
import all IsaWitness.Chip.GB10.SveWordImage
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
public import IsaWitness.Chip.GB10.SveLateReadTerminal
public import IsaWitness.Chip.GB10.Ld1bByteTrace
import all IsaWitness.Std.Base.Memory.Call
import all IsaWitness.Chip.GB10.CntbRegistryInv
import all IsaWitness.Chip.GB10.CntbRegistryReady
public import IsaWitness.Chip.GB10.SveLoadAbort
public import IsaWitness.Chip.GB10.SveFirstLoadFault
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

open IsaWitness.Std.UserView IsaWitness.Chip
private theorem load_walk_error :
    ∃ k l, (wCfg.walkFrom (memOf (SveWordExample.st 0xa400a000#32)) 4096#64 4
      wCfg.startLevel wCfg.tableBase0 {}).2 = .error (k,l) := by
  have failed : (match (wCfg.walkFrom (memOf (SveWordExample.st 0xa400a000#32)) 4096#64 4
      wCfg.startLevel wCfg.tableBase0 {}).2 with | .error _ => true | _ => false) = true := by
    rw [SveWordExample.memOf_st]
    decide +kernel
  generalize (wCfg.walkFrom (memOf (SveWordExample.st 0xa400a000#32)) 4096#64 4
      wCfg.startLevel wCfg.tableBase0 {}).2 = r at failed ⊢
  cases r with
  | ok _ => contradiction
  | error p => exact ⟨p.1,p.2,rfl⟩

private theorem sve_late_read_esr (cfg : ∀ va, cfgAt s va = cfgAt CntbRegistry.start va)
    (wb : WBMap s) (hc : cfgAt s 4094#64 = some c)
    (first : okResult (translate c (memOf s)
      {fetch := false, read := true, write := false, aligned := true} 4094#64) = some (0x20ffe,none))
    (missing : (translate c (memOf s)
      {fetch := false, read := true, write := false, aligned := true} 4096#64).alts.all
        (fun a => match a.outcome,a.update with | .fault ..,none => true | _,_ => false) = true)
    (ha : s.regs.PSTATE.nRW = 0#1) (ram : DataMemoryBacked s) (mem : MemPremises s)
    (hI : ExecInvW [] s s) (hq : SveByteReadQ s 1 acc)
    (addr : Int → BitVec 64) (a0 : addr 0 = 4094#64) (a2 : addr 2 = 4096#64)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (image : memOf s = memOf (SveWordExample.st 0xa400a000#32))
    (zt : Fin 32) (d : BitVec 8) (src : BitVec 128) (t : State)
    (ran : (load 0x25#16 zt 16 addr acc d src).run s = .error (.User (.Error_ExceptionTaken ())) t) :
    ((Release.Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24 ∧
    (Release.Boundary.entryEsr t).getLsbD 6 = false := by
  obtain ⟨v,u,z,ok,_,regs,same,bad,_,_,allRuns,_⟩ :=
    ld1b_late_prefix cfg wb hc first missing ha ram mem hI hq addr a0 a2 latch matched
  cases ran.symm.trans (allRuns zt d src)
  have cfg (va : BitVec 64) : cfgAt s va = cfgAt s1 va := (cfg va).trans (CntbRegistry.same_cfg va)
  have regime : wCfg.regime = .Regime_EL20 :=
    Option.some.inj ((Translate.Proof.cfgAt_facts cfg_eq).choose_spec.regime.symm.trans host_sve)
  have host := (Translate.Proof.cfgAt_facts ((cfg _).trans cfg_eq)).choose_spec.regime.trans
    (congrArg some regime)
  have c0 : cfgAt s 4094#64 = some wCfg :=
    (cfg _).trans ((UserView.cfgAt_sameVARange s1 4094#64 0#64 (by decide)).trans cfg_eq)
  have eq : c = wCfg := Option.some.inj (hc.symm.trans c0)
  subst c
  obtain ⟨inv, pre, tr⟩ := read_step witFp ha ram mem host wb hq hI ok
  have c2 : cfgAt u 4096#64 = some wCfg :=
    (inv.1.1.2.2.2.2.1 4096#64).trans ((cfg _).trans ((UserView.cfgAt_sameVARange s1 4096#64 0#64 (by decide)).trans cfg_eq))
  have me' : memOf u = memOf s := by unfold memOf; rw [same]
  exact sve_read_byte_esr ram mem inv (read_fixed hI hq u) c2 (by rw [me']; exact missing)
    (by rw [me',image]; exact load_walk_error) inv.1.1.1 (regs.symm ▸ latch) (regs.symm ▸ matched) _ bad

end IsaWitness.Chip.GB10
