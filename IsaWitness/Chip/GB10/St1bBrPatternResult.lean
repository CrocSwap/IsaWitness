/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBrPatternWalk
public import IsaWitness.Chip.GB10.SvePatternFrame
public import IsaWitness.Chip.GB10.SvePatternNext
import all IsaWitness.Chip.GB10.SveFetchRegisters
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.UserView.UserView.ReleaseSetupFrameDefs
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.UserView.Cycle.Internal.CycleStmt
import all IsaWitness.Std.Arch.Fetch.FetchStmt
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
public import IsaWitness.Chip.GB10.SveStageOneEntry
public import IsaWitness.Chip.GB10.SveStageOneFrame
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Chip.GB10.SveFetchLength
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.St1bBr.Encode
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

open Forms.Sve Forms.Sve.St1bBr Forms.Sve.Bytes
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

/-- Exact active-lane stores in increasing lane order, including aliasing.
The starting memory includes any fetch update. The last write reaches the
actual decoder state and its memory survives retirement. -/
theorem gb10_st1bBr_pattern_result {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& st1bBr.mask = st1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    cycleA64Word s = some w ∧ final.regs._PC = s.regs._PC + 4#64 ∧
    final.regs.gpr = s.regs.gpr ∧ final.regs._P = s.regs._P ∧ final.regs._Z = s.regs._Z ∧
    ∃ (x : Fields) (sF sX t y : State), ∃ drawn accW pa update,
      encode x = w ∧ (x.rm == 31#5) = false ∧ ReachExec s sF sX drawn w ∧
      (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t ∧
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,update) ∧
      y.mem = applyUpdate c.ee s.mem update ∧ y.regs = Register.SEE.set st1bBr.seeIndex sX.regs ∧
      SveByteWriteQ y 1 accW ∧ final.mem = t.mem ∧
      (let vl := (SimdLength.lengthAt s.regs).toNat
       let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
       let src := zValue (zt x) vl s.regs
       let addr := address (Bytes.base x.rn s.regs,offset x.rm s.regs)
       Completed (fun i => Mem_set (addr i) 1 accW (lowByte src (width x) i))
         ((List.range' 0 (lanes x vl)).filter fun i => Mask.active m (width x) i) y t) := by
  let p : Pattern model := ⟨st1bBrKey,st1bBr⟩
  have hp : p ∈ patterns := by simp [patterns,p]
  obtain ⟨obs,drawn,sF,sX,reach,_,t,_,hDec,_,_,_,gpr,pred,vec,memory,_⟩ :=
    gb10_sve_pattern_frame H matched aligned view p hp hit ok user
  obtain ⟨q,eq,_,sel,_⟩ := sve_fetch_query w p hp hit
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have ready := sve_fetch_ready st1bBr (by decide +kernel) rfl H reach
  have mt := sve_fetch_match H reach matched
  obtain ⟨⟨pa,u,hTr,hMem⟩,gx,px,zx⟩ := sve_stage_one_entry H reach aligned view
  obtain ⟨x,word,rm,regs,y,d,yr,ym,valid,walk⟩ := gb10_st1bBr_pattern_walk (real := real)
    q sX sel ready phase inv.1.1.2.1.2 mt ram access inv t (by rw [eq]; exact hDec)
  rw [regs] at gpr pred vec
  refine ⟨obs,gb10_sve_pattern_next H matched aligned view p hp hit ok user,
    gpr.trans gx,pred.trans px,vec.trans zx,x,sF,sX,t,y,drawn,d,pa,u,word.trans eq,rm,
    reach,hDec,hTr,ym.trans hMem,yr,valid,memory,?_⟩
  have sp := SveFetchExample.setup_field (fun r => r.SP_EL0)
    ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl) H reach
  have ptr : Bytes.base x.rn sX.regs = Bytes.base x.rn s.regs := by
    simp [Bytes.base,sp,gx]
  have off : offset x.rm sX.regs = offset x.rm s.regs := by simp [offset,gx]
  rw [SveFetchExample.length_frame H reach,ptr,off] at walk
  unfold pValue zValue at walk
  rw [zx,px] at walk
  exact walk

end IsaWitness.Chip.GB10
end
