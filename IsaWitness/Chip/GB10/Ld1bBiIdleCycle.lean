/- SPDX-License-Identifier: Apache-2.0 -/
module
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

/-- A zero mask clears the destination within VL. No claim is made about bits above VL.
The only memory effect is the fetch translation update. -/
theorem gb10_ld1bBi_idle_cycle {real : Type} [SailReal real]
    {base : Nat} {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (site : (s.regs._PC.toNat - base,w) ∈
      [(0xa1ba0,0xa400a020#32),(0xa1ba4,0xa401a421#32),
       (0xa1ca0,0xa400a020#32),(0xa1ca4,0xa401a421#32)])
    (x : Forms.Sve.Ld1bBi.Fields) (hx : Forms.Sve.Ld1bBi.encode x = w)
    (mask : Forms.Sve.Bytes.pValue (Forms.Sve.Ld1bBi.pg x)
      (Ld1bRegistry.predicateSize (SimdLength.lengthAt s.regs).toNat) s.regs = 0)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    final.regs._Z[Forms.Sve.Ld1bBi.zt x].extractLsb' 0 (SimdLength.lengthAt s.regs).toNat = 0 ∧
    ∃ pa u, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,u) ∧
      final.mem = applyUpdate c.ee s.mem u := by
  have h : (s.regs._PC.toNat - base,w,ld1bBiKey) ∈
      [(0xa1b8c,0x0420e3e6#32,cntbKey),
       (0xa1b98,0x25221fe0#32,whileloKey),
       (0xa1b9c,0x25221cc1#32,whileloKey),
       (0xa1ba0,0xa400a020#32,ld1bBiKey),
       (0xa1ba4,0xa401a421#32,ld1bBiKey),
       (0xa1ba8,0xe400e000#32,st1bBiKey),
       (0xa1bac,0xe401e401#32,st1bBiKey),
       (0xa1c8c,0x0420e3e6#32,cntbKey),
       (0xa1c98,0x25221fe0#32,whileloKey),
       (0xa1c9c,0x25221cc1#32,whileloKey),
       (0xa1ca0,0xa400a020#32,ld1bBiKey),
       (0xa1ca4,0xa401a421#32,ld1bBiKey),
       (0xa1ca8,0xe400e000#32,st1bBiKey),
       (0xa1cac,0xe401e401#32,st1bBiKey)] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at site
    rcases site with ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩ <;> rw [a]
    · iterate 3 apply List.mem_cons_of_mem
      exact List.mem_cons_self ..
    · iterate 4 apply List.mem_cons_of_mem
      exact List.mem_cons_self ..
    · iterate 10 apply List.mem_cons_of_mem
      exact List.mem_cons_self ..
    · iterate 11 apply List.mem_cons_of_mem
      exact List.mem_cons_self ..
  obtain ⟨_,_,_,sX,reach,_,t,_,hDec,_,_,_,_,_,vec,memory,_⟩ :=
    gb10_sve_stage_one_frame H matched aligned view h ok user
  obtain ⟨q,eq,_,sel,_⟩ := SveLibc.selected_at h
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
