/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveSiteReady
public import IsaWitness.Chip.GB10.SveSiteFinish
public import IsaWitness.Chip.GB10.SveSiteGates
public import IsaWitness.Chip.GB10.SveRetiredUser
public import IsaWitness.Chip.GB10.St1bBiEmptyOutcome
import all IsaWitness.Std.Forms.Sve.St1bBi.Binding
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.St1bBi.Fields
import all IsaWitness.Std.Forms.Sve.St1bBi.Decode
public import IsaWitness.Chip.GB10.SveFetchMatch
public import IsaWitness.Chip.GB10.SveWordMapped
public import IsaWitness.Chip.GB10.Ld1bBiIdleEffect
public import IsaWitness.Chip.GB10.SveRetiredMemory
public import IsaWitness.Chip.GB10.SveRetiredRegs
public import IsaWitness.Chip.GB10.SveStageOneFinish
import all IsaWitness.Chip.GB10.SveFetchRegisters
public import IsaWitness.Chip.GB10.Ld1bBiEmptySafe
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

open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Bytes
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

private theorem sameP (r t : Regs) (i : Fin 16) (h : r._P = t._P) :
    pValue i 16 r = pValue i 16 t := by
  unfold pValue
  rw [h]

open IsaWitness.Std.Forms.Sve.Ld1bBi in
public theorem ld1bBi_site_idle :
    let w := 0xa401a421#32
    ∃ (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      SveFetchHyp s c acc ∧ MatchesChipFull gb10 s.regs ∧ fetchWord? s s.regs._PC = some w ∧
      s.regs._PC = 0x0100000000000000#64 ∧
      s.regs = { (Ld1bRegistry.regsAt 1 0 (-1) (some 123) CntbRegistry.start.regs) with
        _PC := 0x0100000000000000#64 } ∧ pValue 1 16 s.regs = 0 ∧
      ∀ (real : Type) [SailReal real], ∃ final,
        (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧ final.regs.PSTATE.EL = EL0 ∧
          final.mem = s.mem ∧ final.regs._Z[1].extractLsb' 0 128 = 0 := by
  intro w
  obtain ⟨q,eq,_,_,_⟩ := SveLibc.selected_at (pc := 0xa1ba4) (w := 0xa401a421#32)
    (k := ld1bBiKey) (by simp)
  obtain ⟨s,sF,sX,c,acc,drawn,H,mem,matched,view,reach,pc,mx,init⟩ :=
    sve_site_ready 0xa401a421#32 (by decide +kernel)
  let x : Fields := ⟨1,1,1,1⟩
  have enc : encode x = 0xa401a421#32 := by change encode ⟨1,1,1,1⟩ = _; decide +kernel
  obtain ⟨phase,ram,prem,inv⟩ := sve_fetch_frame H reach mem
  obtain ⟨u,ur,um,route⟩ := sve_site_finish H reach init ld1bBi.seeIndex (finish x)
  have hp := SveFetchExample.predicate_frame H reach
  have mask : pValue (pg x) 16 u.regs = 0#16 := by
    have frame : u.regs._P = s.regs._P := by rw [ur]; exact hp
    rw [sameP _ _ _ frame, init]
    rfl
  have live := Decode.cycleExecReady_sameRegs (t := u) ur (cycleExecReady_see sX ld1bBi.seeIndex phase)
  obtain ⟨t,result,tm,_,tp⟩ := Ld1bRegistry.empty_finish_safe x 128 u live
    (.inl (by decide +kernel)) mask
  have umt : MatchesChipFull gb10 u.regs := by
    rw [ur]
    exact sve_fetch_match H reach matched
  have zero := (Ld1bRegistry.idle_effect x 128 (by decide) (by decide) u live umt mask t result).1
  have frame : u.regs._P = s.regs._P := by rw [ur]; exact hp
  rw [sameP _ _ _ frame] at mask
  refine ⟨s,c,acc,H,matched,view,pc,init,mask,?_⟩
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
  refine ⟨final,top,sve_retired_user
    (gb10_sve_fetch_release (real := real) H reach mem q eq matched).2.1 ok retired done,
    (sve_retired_memory tp retired done).1.trans (tm.trans (um.trans mx)),?_⟩
  rw [(sve_retired_regs tp retired done).2.2]
  exact zero

open IsaWitness.Std.Forms.Sve.St1bBi in
public theorem st1bBi_site_idle :
    let w := 0xe401e401#32
    ∃ (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      SveFetchHyp s c acc ∧ MatchesChipFull gb10 s.regs ∧ fetchWord? s s.regs._PC = some w ∧
      s.regs._PC = 0x0100000000000000#64 ∧
      s.regs = { (Ld1bRegistry.regsAt 1 0 (-1) (some 123) CntbRegistry.start.regs) with
        _PC := 0x0100000000000000#64 } ∧ pValue 1 16 s.regs = 0 ∧
      ∀ (real : Type) [SailReal real], ∃ final,
        (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧ final.regs.PSTATE.EL = EL0 ∧
          final.mem = s.mem := by
  intro w
  obtain ⟨q,eq,_,_,_⟩ := SveLibc.selected_at (pc := 0xa1bac) (w := 0xe401e401#32)
    (k := st1bBiKey) (by simp)
  obtain ⟨s,sF,sX,c,acc,drawn,H,mem,matched,view,reach,pc,mx,init⟩ :=
    sve_site_ready 0xe401e401#32 (by decide +kernel)
  let x : Fields := ⟨0,1,1,0,1⟩
  have enc : encode x = 0xe401e401#32 := by change encode ⟨0,1,1,0,1⟩ = _; decide +kernel
  obtain ⟨phase,ram,prem,inv⟩ := sve_fetch_frame H reach mem
  obtain ⟨u,ur,um,route⟩ := sve_site_finish H reach init st1bBi.seeIndex (finish x)
  have hp := SveFetchExample.predicate_frame H reach
  have mask : pValue (pg x) 16 u.regs = 0#16 := by
    have frame : u.regs._P = s.regs._P := by rw [ur]; exact hp
    rw [sameP _ _ _ frame, init]
    rfl
  have live := Decode.cycleExecReady_sameRegs (t := u) ur (cycleExecReady_see sX st1bBi.seeIndex phase)
  obtain ⟨t,result,tm,_,tp⟩ := St1bBiRegistry.empty_finish_safe x 128 u live
    (.inl (by decide +kernel)) mask
  have frame : u.regs._P = s.regs._P := by rw [ur]; exact hp
  rw [sameP _ _ _ frame] at mask
  refine ⟨s,c,acc,H,matched,view,pc,init,mask,?_⟩
  intro real _
  have dec : (__DecodeA64 (real := real) sX.regs._PC.toNat w : SailM Unit) sX = .ok () t := by
    have ready := sve_fetch_ready st1bBi (by decide +kernel) rfl H reach
    let entry : State := {sX with regs := Register.SEE.set st1bBi.seeIndex sX.regs}
    have on := (sve_site_gates H reach init).2.2.2.2.2.2.2.2.2.2.1
    unfold w
    rw [← enc,(binding x).dispatch real _ sX (decide_eq_true ready.seeLt)]
    exact (decode_eq x entry true ⟨ready.el0,ready.aarch64,ready.noAArch32Above,ready.aa64el0,
      ready.securityEncoding,ready.implementationParameters⟩ on).trans (route.trans result)
  have ok := sve_decode_ok phase dec
  obtain ⟨u,final,top,retired,done⟩ := gb10_sve_top_retired H reach mem q eq matched ok
  refine ⟨final,top,sve_retired_user
    (gb10_sve_fetch_release (real := real) H reach mem q eq matched).2.1 ok retired done,
    (sve_retired_memory tp retired done).1.trans (tm.trans (um.trans mx))⟩

end IsaWitness.Chip.GB10
