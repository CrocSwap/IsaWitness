/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
public import IsaWitness.Chip.GB10.SveLateCfg
public import IsaWitness.Chip.GB10.Ld1bLateDecode
public import IsaWitness.Chip.GB10.SveLateReadTerminal
import all IsaWitness.Chip.GB10.SveLateReadMapping
import all IsaWitness.Chip.GB10.SveLateWB
import all IsaWitness.Chip.GB10.SveWordImage
import all IsaWitness.Chip.GB10.SveFetchRegisters
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.CntbRegistryInv
import all IsaWitness.Std.Kit.Translate.Internal.View
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Chip.GB10.SveSiteFinish
public import IsaWitness.Chip.GB10.SveStageOneByte
public import IsaWitness.Chip.GB10.SveWalkFrame
public import IsaWitness.Chip.GB10.SveCrossFaultSat
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
public import IsaWitness.Chip.GB10.Ld1bBiSeedCut
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Binding
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Fields
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Decode
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.VectorCycleReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Model.SimdAccess
public import IsaWitness.Chip.GB10.SveDecodeOk
public import IsaWitness.Chip.GB10.SveTopOutcome
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false

open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ld1bBi IsaWitness.Std.Forms.Sve.Bytes
open IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
open IsaWitness.Std.Translate
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

private theorem ld1b_late_taken {s sF sX : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn 0xa400a000#32)
    (matched : MatchesChipFull gb10 s.regs)
    (init : s.regs = Ld1bRegistry.regsAt 0x25 4094 (-1) (some 0xab) CntbRegistry.start.regs)
    (hm : sX.mem = (SveWordExample.st 0xa400a000#32).mem) :
    ∃ z, z.mem = sX.mem ∧ ∀ (real : Type) [SailReal real],
      (__DecodeExecute (real := real) .__A64 0xa400a000#32 : SailM Unit) sX =
        .error (.User (.Error_ExceptionTaken ())) z := by
  let x : Fields := ⟨0,0,0,0⟩
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,prem,inv⟩ := sve_fetch_frame H reach mem
  obtain ⟨u,ur,um,route⟩ := ld1b_late_decode H reach init
  have hp := SveFetchExample.predicate_frame H reach
  have hg := SveFetchExample.setup_field (fun r => r.gpr)
    ⟨fun _ _ => rfl,fun _ => rfl,fun _ _ _ _ => rfl,fun _ _ => rfl⟩ (fun _ => rfl) H reach
  have mask : pValue (pg x) 16 u.regs = 0x25#16 := by
    unfold pValue
    rw [ur]
    change Sail.BitVec.castWidth (Sail.BitVec.extractLsb (sX.regs._P[(pg x).val]'(pg x).isLt) (Sail.Int.toNatChecked (16 -i 1)) 0) = 0x25#16
    rw [hp,init]
    rfl
  have base0 : Bytes.base x.rn u.regs = 4094#64 := by
    rw [ur]
    change (sX.regs.gpr[x.rn.toNat]?).getD 0 = 4094#64
    rw [hg,init]
    rfl
  obtain ⟨v,initial,data,seed,vr,vm,_,go⟩ :=
    Ld1bRegistry.seed_cut x 128 u 0x25#16 mask (by decide +kernel) (.inl (by decide +kernel))
  have regs := vr.trans ur
  have same := vm.trans um
  have live := Decode.cycleExecReady_sameRegs (t := v) regs (cycleExecReady_see sX ld1bBi.seeIndex phase)
  obtain ⟨back,mp,iv⟩ := sve_walk_frame ram prem inv regs same live
  have cfg := sve_late_cfg H reach init regs
  have wb := SveLate.wb cfg (same.trans hm)
  have hc : cfgAt v 4094#64 = some wCfg :=
    (cfg _).trans ((CntbRegistry.same_cfg _).trans
      ((UserView.cfgAt_sameVARange _ 4094#64 0#64 (by decide)).trans cfg_eq))
  have me : memOf v = memOf (SveWordExample.st 0xa400a000#32) := by unfold memOf; rw [same,hm]
  have qv := sveByteReadQ_accSVEV2 v false true true seed
  have enc : ThisInstrA64 v.regs := by rw [regs]; exact thisInstrA64_iff.2 ((thisInstrA64_iff (r := sX.regs)).1 inv.1.1.2.1.2)
  have mt : MatchesChipFull gb10 v.regs := by rw [regs]; exact sve_fetch_match H reach matched
  obtain ⟨z,bad,_,_,kept,_⟩ := sve_late_read_terminal cfg wb hc
    (by rw [me]; exact SveLate.rdMapped) (by rw [me]; exact SveLate.rdMissing)
    iv.1.1.1.1.user.aarch64 back mp iv qv (address 0 16 4094) rfl rfl (zt x) data initial enc mt
  have result : (finish x 128).run u = .error (.User (.Error_ExceptionTaken ())) z := by
    refine go.trans ?_
    rw [base0,← vr]
    exact bad
  refine ⟨z,kept.trans same,?_⟩
  intro real _
  have dec := (route real).trans result
  have clean : NoSee ((__DecodeA64 (real := real) sX.regs._PC.toNat 0xa400a000#32 : SailM Unit) sX) := by
    rw [dec]
    rfl
  exact (decodeExecute_eq_of_noSee _ sX ((cycleExecReady_iff sX).1 phase).1.off clean).trans dec

end IsaWitness.Chip.GB10
