/- SPDX-License-Identifier: Apache-2.0 -/
module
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

/-- Full user return for both CNTB sites. The instruction writes X6 only.
Memory includes the fetch translation update, if any. -/
public theorem gb10_cntb_stage_one_cycle {real : Type} [SailReal real]
    {base : Nat} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some 0x0420e3e6#32)
    (site : s.regs._PC.toNat - base = 0xa1b8c ∨ s.regs._PC.toNat - base = 0xa1c8c)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    final.regs._PC = s.regs._PC + 4#64 ∧
    final.regs.gpr = s.regs.gpr.setIfInBounds 6 (countValue 0#4 31#5 s.regs) ∧
    final.regs._P = s.regs._P ∧ final.regs._Z = s.regs._Z ∧
    ∃ pa u, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,u) ∧
      final.mem = applyUpdate c.ee s.mem u := by
  obtain ⟨_,_,_,sX,reach,_,t,_,hDec,hPmu,hEnd,live,gpr,pred,vec,memory,_⟩ :=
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
  obtain ⟨regs,memT,_⟩ := gb10_cntb_stage_one_frame _ sX ready phase inv.1.1.2.1.2
    (sve_fetch_match H reach matched) t hDec
  obtain ⟨pc,branch⟩ := sve_reached_pc H reach
  have hBranch : t.regs.__BranchTaken = false := by rw [regs]; exact branch
  have enc : ThisInstrA64 t.regs := by
    rw [regs,thisInstrA64_iff]
    exact thisInstrA64_iff.mp inv.1.1.2.1.2
  obtain ⟨⟨pa,u,tr,memX⟩,gx,px,zx⟩ := sve_stage_one_entry H reach aligned view
  have count : countValue 0#4 31#5 sX.regs = countValue 0#4 31#5 s.regs := by
    unfold countValue
    rw [SveFetchExample.length_frame H reach]
  refine ⟨?_,?_,?_,?_,pa,u,tr,memory.trans (memT.trans memX)⟩
  · rw [sve_retired_pc live enc hBranch hPmu hEnd,regs]
    exact congrArg (fun v : BitVec 64 => v + 4#64) pc
  · rw [gpr,regs]
    change sX.regs.gpr.setIfInBounds 6 (countValue 0#4 31#5 sX.regs) = _
    rw [count,gx]
  · rw [pred,regs]; exact px
  · rw [vec,regs]; exact zx

end IsaWitness.Chip.GB10
