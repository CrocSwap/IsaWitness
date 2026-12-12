/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiStageOneIdle
public import IsaWitness.Chip.GB10.SveStageOneEntry
public import IsaWitness.Chip.GB10.SveStageOneFrame
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Chip.GB10.SveFetchLength
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

/-- All four ST1B BI sites preserve general, vector and predicate registers on user return. -/
theorem gb10_st1bBi_stage_one_cycle {real : Type} [SailReal real]
    {base : Nat} {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (site : (s.regs._PC.toNat - base,w) ∈
      [(0xa1ba8,0xe400e000#32),(0xa1bac,0xe401e401#32),
       (0xa1ca8,0xe400e000#32),(0xa1cac,0xe401e401#32)])
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    final.regs.gpr = s.regs.gpr ∧ final.regs._P = s.regs._P ∧ final.regs._Z = s.regs._Z ∧
    (∀ x : Forms.Sve.St1bBi.Fields, Forms.Sve.St1bBi.encode x = w →
      Forms.Sve.Bytes.pValue (Forms.Sve.St1bBi.pg x)
        (St1bBiRegistry.predicateSize (SimdLength.lengthAt s.regs).toNat) s.regs = 0 →
      ∃ pa u, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,u) ∧
        final.mem = applyUpdate c.ee s.mem u) := by
  have hBase : (w.extractLsb' 5 5).toNat ≠ 31 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at site
    rcases site with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide +kernel
  have h : (s.regs._PC.toNat - base,w,st1bBiKey) ∈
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
    · iterate 5 apply List.mem_cons_of_mem
      exact List.mem_cons_self ..
    · iterate 6 apply List.mem_cons_of_mem
      exact List.mem_cons_self ..
    · iterate 12 apply List.mem_cons_of_mem
      exact List.mem_cons_self ..
    · iterate 13 apply List.mem_cons_of_mem
      exact List.mem_cons_self ..
  obtain ⟨_,_,_,sX,reach,_,t,_,hDec,_,_,_,gpr,pred,vec,memory,_⟩ :=
    gb10_sve_stage_one_frame H matched aligned view h ok user
  obtain ⟨q,eq,_,sel,_⟩ := SveLibc.selected_at h
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have ready := sve_fetch_ready st1bBi (by decide +kernel) rfl H reach
  have mt := sve_fetch_match H reach matched
  obtain ⟨⟨pa,u,hTr,hMem⟩,gx,px,zx⟩ := sve_stage_one_entry H reach aligned view
  have regs := gb10_st1bBi_stage_one_frame (real := real) q sX sel ready phase inv.1.1.2.1.2
    mt ram access inv t (by rw [eq]; exact hDec)
  rw [gpr,pred,vec,regs]
  refine ⟨gx,px,zx,?_⟩
  intro x hx hMask
  rw [← hx,Forms.Sve.St1bBi.field_rn] at hBase
  have dec := gb10_st1bBi_stage_one_idle (real := real) x sX ready phase inv.1.1.2.1.2
    mt ram access inv t (by rw [hx]; exact hDec)
  refine ⟨pa,u,hTr,memory.trans ((dec.2 hBase ?_).trans hMem)⟩
  unfold Forms.Sve.Bytes.pValue at *
  rw [SveFetchExample.length_frame H reach,px]
  exact hMask

end IsaWitness.Chip.GB10
end
