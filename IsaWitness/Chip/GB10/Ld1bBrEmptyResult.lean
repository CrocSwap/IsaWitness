/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBrPatternResult
import all IsaWitness.Chip.GB10.Ld1bBiIdleEffect
import all IsaWitness.Std.Forms.Sve.Bytes.Load
import all IsaWitness.Std.Forms.Sve.Bytes.Walk
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Encode
public import IsaWitness.Chip.GB10.SvePatternFrame
public import IsaWitness.Chip.GB10.SvePatternNext
public import IsaWitness.Chip.GB10.SveStageOneEntry
public import IsaWitness.Chip.GB10.Ld1bBrPatternWalk
public import IsaWitness.Chip.GB10.Ld1bBrStageOneFrame
import all IsaWitness.Chip.GB10.SveFetchLength
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Chip.GB10.SveWordRetires
public import IsaWitness.Chip.GB10.SveRetiredMemory
public import IsaWitness.Chip.GB10.SveRetiredRegs
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

open Forms.Sve Forms.Sve.Ld1bBr SimdLength Forms.Sve.Bytes
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

open Ld1bRegistry

theorem gb10_ld1bBr_empty_result {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& ld1bBr.mask = ld1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    cycleA64Word s = some w ∧ final.regs._PC = s.regs._PC + 4#64 ∧
    final.regs.gpr = s.regs.gpr ∧ final.regs._P = s.regs._P ∧
    ∀ x : Fields, encode x = w →
      Mask.anyActive (Bytes.pValue (pg x) (Ld1bRegistry.predicateSize (SimdLength.lengthAt s.regs).toNat) s.regs) 8 = false →
      final.regs._Z[zt x].extractLsb' 0 (SimdLength.lengthAt s.regs).toNat = 0 ∧
      ∃ pa u, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,u) ∧
        final.mem = applyUpdate c.ee s.mem u := by
  obtain ⟨obs,pc,gpr,pred,_,_,sX,t,_,y,_,word,⟨pa,u,hTr,hMem⟩,_,px,_,len,_,_,_,vec,memory,_,_,walk⟩ :=
    gb10_ld1bBr_pattern_result H matched aligned view hit ok user
  refine ⟨obs,pc,gpr,pred,?_⟩
  intro x hx off
  have eq : y = x := encode_inj (word.trans hx.symm)
  subst y
  have mask := (ld1b_inactive_mask _).mp off
  rw [len] at walk
  obtain ⟨v,_,desc,data,init,_,_,vm,_,hLoad,_⟩ := walk
  have valid : ValidImplementedVectorLength (lengthAt s.regs) := roundedLength_valid _ _
  simp [ValidImplementedVectorLength] at valid
  let vl := (lengthAt s.regs).toNat
  have hv : vl ≤ 2048 := by unfold vl; omega
  have covers : vl ≤ 8 * predicateSize vl := by
    change vl ≤ 8 * Sail.Int.toNatChecked ((vl : Int) / 8)
    unfold Sail.Int.toNatChecked vl
    split <;> omega
  have m : pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8))
      (Register.SEE.set ld1bBr.seeIndex sX.regs) = 0 := by
    change pValue _ _ sX.regs = 0
    unfold pValue
    rw [px]
    exact mask
  rw [m] at hLoad
  let r := Register.SEE.set ld1bBr.seeIndex sX.regs
  change (load (0 : BitVec (predicateSize vl)) (zt x) (predicateSize vl)
    (address (Bytes.base x.rn r,offset x.rm r)) desc data init).run v = .ok () t at hLoad
  unfold load at hLoad
  rw [idle_walk_zero (p := predicateSize vl) _ _ _ _ _ _ (fun j _ => sve_active_zero _ 8 j),
    clear_all _ _ covers] at hLoad
  obtain ⟨z,wt,tm,zero⟩ := write_idle v (zt x) vl hv
  cases wt.symm.trans hLoad
  rw [vec]
  exact ⟨zero,pa,u,hTr,memory.trans (tm.trans (vm.trans hMem))⟩

end IsaWitness.Chip.GB10
end
