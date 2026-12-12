/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFlagsFrame
public import IsaWitness.Chip.GB10.SveRetiredFlags
public import IsaWitness.Chip.GB10.CntbStageOneFrame
public import IsaWitness.Chip.GB10.SveStageOneEntry
public import IsaWitness.Chip.GB10.SveRetiredPc
public import IsaWitness.Chip.GB10.SveReachedPc
import all IsaWitness.Std.Kit.AddSubShift.Core.Defs
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Forms.Sve.Cntb.FinishDefs
import all IsaWitness.Chip.GB10.SveFetchLength
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Cntb IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.Translate
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

public theorem gb10_cntb_keeps_flags {real : Type} [SailReal real]
    {base : Nat} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some 0x0420e3e6#32)
    (site : s.regs._PC.toNat - base = 0xa1b8c ∨ s.regs._PC.toNat - base = 0xa1c8c)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    final.regs.PSTATE.N = s.regs.PSTATE.N ∧ final.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    final.regs.PSTATE.C = s.regs.PSTATE.C ∧ final.regs.PSTATE.V = s.regs.PSTATE.V := by
  obtain ⟨_,_,_,sX,reach,_,t,_,hDec,hPmu,hEnd,live,_⟩ :=
    gb10_sve_stage_one_frame (base := base) (k := cntbKey) H matched aligned view
      (by
        rcases site with a | a <;> rw [a]
        · exact List.mem_cons_self ..
        · iterate 7 apply List.mem_cons_of_mem
          exact List.mem_cons_self ..) ok user
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,_,_,inv⟩ := sve_fetch_frame H reach mem
  have ready := sve_fetch_ready cntb (by decide +kernel) rfl H reach
  have x : encode ⟨0#4,31#5,6#5⟩ = 0x0420e3e6#32 := by decide +kernel
  rw [← x] at hDec
  obtain ⟨regs,_⟩ := gb10_cntb_stage_one_frame _ sX ready phase inv.1.1.2.1.2
    (sve_fetch_match H reach matched) t hDec
  obtain ⟨n,z,cflag,v⟩ := sve_retired_flags live hPmu hEnd
  rw [n,z,cflag,v,regs]
  exact sve_fetch_flags H reach

end IsaWitness.Chip.GB10
