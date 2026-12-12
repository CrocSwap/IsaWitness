/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveSiteReady
public import IsaWitness.Chip.GB10.SveSiteByte
public import IsaWitness.Chip.GB10.SveSiteFinish
public import IsaWitness.Chip.GB10.SveSiteGates
public import IsaWitness.Chip.GB10.SveRetiredUser
import all IsaWitness.Chip.GB10.SveFetchRegisters
public import IsaWitness.Chip.GB10.Ld1bBiEmptySafe
public import IsaWitness.Chip.GB10.SveMappedNext
public import IsaWitness.Chip.GB10.Ld1bFirstLow
public import IsaWitness.Chip.GB10.SveRetiredRegs
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
public import IsaWitness.Chip.GB10.SveStageOneFinish
public import IsaWitness.Chip.GB10.SveStageOneByte
public import IsaWitness.Chip.GB10.SveWalkFrame
public import IsaWitness.Chip.GB10.SveCrossFaultSat
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
public import IsaWitness.Chip.GB10.Ld1bBiSeedCut
public import IsaWitness.Chip.GB10.Ld1bOneLane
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
public import IsaWitness.Chip.GB10.SveWordWitness
public import IsaWitness.Chip.GB10.SveLibcSelect

namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false

open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ld1bBi IsaWitness.Std.Forms.Sve.Bytes
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

private theorem activeSite :
    let w := 0xa400a020#32
    ∃ (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      SveFetchHyp s c acc ∧ MatchesChipFull gb10 s.regs ∧ fetchWord? s s.regs._PC = some w ∧
      s.regs._PC = 0x0100000000000000#64 ∧
      ∀ (real : Type) [SailReal real], ∃ final,
        (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧ final.regs.PSTATE.EL = EL0 := by
  intro w
  obtain ⟨q,eq,_,_,_⟩ := SveLibc.selected_at (pc := 0xa1ba0) (w := 0xa400a020#32)
    (k := ld1bBiKey) (by simp)
  obtain ⟨s,sF,sX,c,acc,drawn,H,mem,matched,view,reach,init,hg,hp,hz,mapping⟩ :=
    sve_site_byte 0xa400a020#32 (by decide +kernel)
  let x : Fields := ⟨0,0,1,0⟩
  have enc : encode x = 0xa400a020#32 := by change encode ⟨0,0,1,0⟩ = _; decide +kernel
  obtain ⟨phase,ram,prem,inv⟩ := sve_fetch_frame H reach mem
  obtain ⟨u,ur,um,route⟩ := sve_site_finish H reach init ld1bBi.seeIndex (finish x)
  have mask : pValue (pg x) 16 u.regs = 1#16 := by
    unfold pValue
    rw [ur]
    change Sail.BitVec.castWidth (Sail.BitVec.extractLsb sX.regs._P[pg x] (Sail.Int.toNatChecked (16 -i 1)) 0) = 1#16
    rw [hp,init]
    rfl
  have base0 : Bytes.base x.rn u.regs = 0#64 := by
    rw [ur]
    change (sX.regs.gpr[x.rn.toNat]?).getD 0 = 0#64
    rw [hg,init]
    rfl
  obtain ⟨v,initial,data,seed,vr,vm,_,go⟩ :=
    Ld1bRegistry.seed_cut x 128 u 1#16 mask (by decide +kernel) (.inl (by decide +kernel))
  have regs := vr.trans ur
  have same := vm.trans um
  have live := Decode.cycleExecReady_sameRegs (t := v) regs (cycleExecReady_see sX ld1bBi.seeIndex phase)
  obtain ⟨back,mp,iv⟩ := sve_walk_frame ram prem inv regs same live
  obtain ⟨cfg,rd,wr⟩ := mapping v _ regs same
  have qv := sveByteReadQ_accSVEV2 v false true true seed
  obtain ⟨value,r,ok,_,_,read⟩ := sve_first_byte back mp iv qv cfg rd
  obtain ⟨t,loaded,_,write,_⟩ := Ld1bRegistry.one_lane ok data initial
  have result : (finish x 128).run u = .ok () t := by
    refine go.trans ?_
    rw [base0,← vr]
    exact loaded
  refine ⟨s,c,acc,H,matched,view,by rw [init],?_⟩
  intro real _
  have dec : (__DecodeA64 (real := real) sX.regs._PC.toNat w : SailM Unit) sX = .ok () t := by
    have ready := sve_fetch_ready ld1bBi (by decide +kernel) rfl H reach
    let entry : State := {sX with regs := Register.SEE.set ld1bBi.seeIndex sX.regs}
    have on := (sve_site_gates H reach init).2.2.2.2.2.2.2.2.2.2.1
    unfold w
    rw [← enc,(binding x).dispatch real _ sX (decide_eq_true ready.seeLt)]
    exact (decode_eq x entry true ⟨ready.el0,ready.aarch64,ready.noAArch32Above,ready.aa64el0,
      ready.securityEncoding,ready.implementationParameters⟩ on).trans (route.trans result)
  have ok := sve_decode_ok phase dec
  obtain ⟨u,final,top,retired,done⟩ := gb10_sve_top_retired H reach mem q eq matched ok
  exact ⟨final,top,sve_retired_user
    (gb10_sve_fetch_release (real := real) H reach mem q eq matched).2.1 ok retired done⟩

private theorem idleSite :
    let w := 0xa401a421#32
    ∃ (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      SveFetchHyp s c acc ∧ MatchesChipFull gb10 s.regs ∧ fetchWord? s s.regs._PC = some w ∧
      s.regs._PC = 0x0100000000000000#64 ∧
      ∀ (real : Type) [SailReal real], ∃ final,
        (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧ final.regs.PSTATE.EL = EL0 := by
  intro w
  obtain ⟨q,eq,_,_,_⟩ := SveLibc.selected_at (pc := 0xa1ba4) (w := 0xa401a421#32)
    (k := ld1bBiKey) (by simp)
  obtain ⟨s,sF,sX,c,acc,drawn,H,mem,matched,view,reach,_,_,init⟩ :=
    sve_site_ready 0xa401a421#32 (by decide +kernel)
  let x : Fields := ⟨1,1,1,1⟩
  have enc : encode x = 0xa401a421#32 := by change encode ⟨1,1,1,1⟩ = _; decide +kernel
  obtain ⟨phase,ram,prem,inv⟩ := sve_fetch_frame H reach mem
  obtain ⟨u,ur,um,route⟩ := sve_site_finish H reach init ld1bBi.seeIndex (finish x)
  have hp := SveFetchExample.predicate_frame H reach
  have mask : pValue (pg x) 16 u.regs = 0#16 := by
    unfold pValue
    rw [ur]
    change Sail.BitVec.castWidth (Sail.BitVec.extractLsb sX.regs._P[pg x] (Sail.Int.toNatChecked (16 -i 1)) 0) = 0#16
    rw [hp,init]
    rfl
  have live := Decode.cycleExecReady_sameRegs (t := u) ur (cycleExecReady_see sX ld1bBi.seeIndex phase)
  obtain ⟨t,result,tm,_,_⟩ := Ld1bRegistry.empty_finish_safe x 128 u live
    (.inl (by decide +kernel)) mask
  refine ⟨s,c,acc,H,matched,view,by rw [init],?_⟩
  intro real _
  have dec : (__DecodeA64 (real := real) sX.regs._PC.toNat w : SailM Unit) sX = .ok () t := by
    have ready := sve_fetch_ready ld1bBi (by decide +kernel) rfl H reach
    let entry : State := {sX with regs := Register.SEE.set ld1bBi.seeIndex sX.regs}
    have on := (sve_site_gates H reach init).2.2.2.2.2.2.2.2.2.2.1
    unfold w
    rw [← enc,(binding x).dispatch real _ sX (decide_eq_true ready.seeLt)]
    exact (decode_eq x entry true ⟨ready.el0,ready.aarch64,ready.noAArch32Above,ready.aa64el0,
      ready.securityEncoding,ready.implementationParameters⟩ on).trans (route.trans result)
  have ok := sve_decode_ok phase dec
  obtain ⟨u,final,top,retired,done⟩ := gb10_sve_top_retired H reach mem q eq matched ok
  exact ⟨final,top,sve_retired_user
    (gb10_sve_fetch_release (real := real) H reach mem q eq matched).2.1 ok retired done⟩

public theorem ld1bBi_site_retired (w : BitVec 32) (hw : w ∈ [0xa400a020#32,0xa401a421#32]) :
    ∃ (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      SveFetchHyp s c acc ∧ MatchesChipFull gb10 s.regs ∧ fetchWord? s s.regs._PC = some w ∧
      s.regs._PC = 0x0100000000000000#64 ∧
      ∀ (real : Type) [SailReal real], ∃ final,
        (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧ final.regs.PSTATE.EL = EL0 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact activeSite
  · exact idleSite

end IsaWitness.Chip.GB10
