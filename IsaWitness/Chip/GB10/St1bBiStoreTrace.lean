/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiDecodeTrace
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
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

open Forms.Sve Forms.Sve.St1bBi Forms.Sve.Bytes
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

/-- Exact active-lane stores in increasing lane order, including aliasing.
The starting memory includes any fetch update. The last write reaches the
actual decoder state and its memory survives retirement. -/
theorem gb10_st1bBi_store_trace {real : Type} [SailReal real]
    {base : Nat} {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (site : (s.regs._PC.toNat - base,w) ∈
      [(0xa1ba8,0xe400e000#32),(0xa1bac,0xe401e401#32),
       (0xa1ca8,0xe400e000#32),(0xa1cac,0xe401e401#32)])
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    ∃ (x : Fields) (sF sX t y : State), ∃ drawn accW pa update,
      encode x = w ∧ width x = 8 ∧ ReachExec s sF sX drawn w ∧
      (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t ∧
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,update) ∧
      y.mem = applyUpdate c.ee s.mem update ∧ y.regs = Register.SEE.set st1bBi.seeIndex sX.regs ∧
      SveByteWriteQ y 1 accW ∧ final.mem = t.mem ∧
      (let vl := (SimdLength.lengthAt s.regs).toNat
       let m := pValue (pg x) (St1bBiRegistry.predicateSize vl) s.regs
       let src := zValue (zt x) vl s.regs
       let addr := address x.imm4.toInt (lanes x vl) (Bytes.base x.rn s.regs)
       Completed (fun i => Mem_set (addr i) 1 accW (lowByte src (width x) i))
         ((List.range' 0 (lanes x vl)).filter fun i => Mask.active m (width x) i) y t) := by
  obtain ⟨x,word,byte,nonsp⟩ : ∃ x : Fields, encode x = w ∧ width x = 8 ∧ x.rn.toNat ≠ 31 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at site
    rcases site with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact ⟨⟨0,0,0,0,0⟩,by decide +kernel⟩
    · exact ⟨⟨0,1,1,0,1⟩,by decide +kernel⟩
    · exact ⟨⟨0,0,0,0,0⟩,by decide +kernel⟩
    · exact ⟨⟨0,1,1,0,1⟩,by decide +kernel⟩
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
  obtain ⟨_,drawn,sF,sX,reach,_,t,_,hDec,_,_,_,_,_,_,memory,_⟩ :=
    gb10_sve_stage_one_frame H matched aligned view h ok user
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have ready := sve_fetch_ready st1bBi (by decide +kernel) rfl H reach
  have mt := sve_fetch_match H reach matched
  obtain ⟨⟨pa,u,hTr,hMem⟩,gx,px,zx⟩ := sve_stage_one_entry H reach aligned view
  obtain ⟨y,d,yr,ym,q,walk⟩ := gb10_st1bBi_stage_one_completed (real := real) x byte nonsp sX
    ready phase inv.1.1.2.1.2 mt ram access inv t (by rw [word]; exact hDec)
  refine ⟨x,sF,sX,t,y,drawn,d,pa,u,word,byte,reach,hDec,hTr,ym.trans hMem,yr,q,memory,?_⟩
  have ptr : Bytes.base x.rn sX.regs = Bytes.base x.rn s.regs := by
    simp [Bytes.base,nonsp,gx]
  rw [SveFetchExample.length_frame H reach,ptr] at walk
  unfold pValue zValue at walk
  rw [zx,px] at walk
  exact walk

end IsaWitness.Chip.GB10
end
