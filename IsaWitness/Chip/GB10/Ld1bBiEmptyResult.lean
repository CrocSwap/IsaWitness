/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiPatternResult
public import IsaWitness.Chip.GB10.Ld1bInactiveMask
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
public import IsaWitness.Chip.GB10.Ld1bBiStageOneIdle
import all IsaWitness.Chip.GB10.SveFetchLength
import all IsaWitness.Std.Forms.Sve.Bytes.Read
public import IsaWitness.Chip.GB10.SveStageOneEntry
public import IsaWitness.Chip.GB10.SveStageOneFrame
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

open Forms.Sve Forms.Sve.Ld1bBi

/-- With no active bytes, any immediate load returning to EL0 clears
the low VL destination bits and leaves just the fetch update in memory. -/
theorem gb10_ld1bBi_empty_result {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& ld1bBi.mask = ld1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    cycleA64Word s = some w ∧ final.regs._PC = s.regs._PC + 4#64 ∧
    final.regs.gpr = s.regs.gpr ∧ final.regs._P = s.regs._P ∧
    ∀ x : Fields, encode x = w →
      Mask.anyActive (Bytes.pValue (pg x) (Ld1bRegistry.predicateSize (SimdLength.lengthAt s.regs).toNat) s.regs) 8 = false →
      final.regs._Z[zt x].extractLsb' 0 (SimdLength.lengthAt s.regs).toNat = 0 ∧
      ∃ pa u, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,u) ∧
        final.mem = applyUpdate c.ee s.mem u := by
  obtain ⟨obs,pc,gpr,pred,_,_,sX,t,_,_,reach,_,_,_,_,_,_,hDec,_,_,vec,memory,_⟩ :=
    gb10_ld1bBi_pattern_result H matched aligned view hit ok user
  refine ⟨obs,pc,gpr,pred,?_⟩
  intro x hx off
  have mask := (ld1b_inactive_mask _).mp off
  let p : Pattern model := ⟨ld1bBiKey,ld1bBi⟩
  obtain ⟨q,eq,_,sel,_⟩ := sve_fetch_query w p (by simp [patterns,p]) hit
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have ready := sve_fetch_ready ld1bBi (by decide +kernel) rfl H reach
  rw [← eq] at hDec
  obtain ⟨⟨pa,u,hTr,hMem⟩,_,px,_⟩ := sve_stage_one_entry H reach aligned view
  have len := SveFetchExample.length_frame H reach
  obtain ⟨zero,hm⟩ := gb10_ld1bBi_stage_one_idle q sX sel ready phase inv.1.1.2.1.2
    (sve_fetch_match H reach matched) ram access inv x (hx.trans eq.symm)
    (by unfold Forms.Sve.Bytes.pValue at *; rw [len,px]; exact mask) t hDec
  rw [len] at zero
  rw [vec]
  exact ⟨zero,pa,u,hTr,memory.trans (hm.trans hMem)⟩

end IsaWitness.Chip.GB10
end
