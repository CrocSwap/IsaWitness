/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiAbortMemory
public import IsaWitness.Chip.GB10.SvePatternFootprint
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
public import IsaWitness.Chip.GB10.SveStageOneEntry
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000

open Forms.Sve Forms.Sve.St1bBi Forms.Sve.Bytes Leak.Sve SimdLength

/-- An observed exceptional ST1B immediate cycle has only the fetch
update or carries the completed prefix and exact faulting store update. -/
theorem gb10_st1bBi_fault_result {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& st1bBi.mask = st1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (obs : cycleA64Word s = some w) (above : final.regs.PSTATE.EL ≠ EL0) :
    ∃ drawn sF sX z ex, ReachExec s sF sX drawn w ∧
      (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
      final.mem = z.mem ∧
      ∃ pa update, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,update) ∧
        sX.mem = applyUpdate c.ee s.mem update ∧
        (final.mem = applyUpdate c.ee s.mem update ∨ ex = .Error_ExceptionTaken () ∧
          ∃ x : Fields, encode x = w ∧
          let vl := (lengthAt sX.regs).toNat
          let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) sX.regs
          let src := zValue (zt x) vl sX.regs
          let addr := address x.imm4.toInt (lanes x vl) (Bytes.base x.rn sX.regs)
          Mask.anyActive m (width x) = true ∧
          ∃ (y : State) (acc : AccessDescriptor), y.regs = Register.SEE.set st1bBi.seeIndex sX.regs ∧ y.mem = sX.mem ∧ SveByteWriteQ y 1 acc ∧
            ∃ (done : List Nat) (i : Nat) (rest : List Nat) (u : State),
              ((List.range' 0 (lanes x vl)).filter fun j : Nat => Mask.active m (width x) j) = done ++ i :: rest ∧
              Completed (fun j => Mem_set (addr j) 1 acc (lowByte src (width x) j)) done y u ∧
              u.regs = y.regs ∧ ExecInvW [] y u ∧
              Mem_set (addr i) 1 acc (lowByte src (width x) i) u = .error (.User (.Error_ExceptionTaken ())) z ∧
              SveAbortTrace (addr i) acc y.regs z ∧ St1bFaultMemory (addr i) acc u z) := by
  let p : Pattern model := ⟨st1bBiKey,st1bBi⟩
  have hp : p ∈ patterns := by simp [patterns,p]
  obtain ⟨drawn,sF,sX,z,ex,reach,dec,last⟩ :=
    gb10_sve_pattern_error_mem H matched aligned view p hp hit ok obs above
  obtain ⟨⟨pa,update,tr,hm⟩,_⟩ := sve_stage_one_entry H reach aligned view
  refine ⟨drawn,sF,sX,z,ex,reach,dec,last,pa,update,tr,hm,?_⟩
  obtain ⟨q,eq,_,sel,_⟩ := sve_fetch_query w p hp hit
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have ready := sve_fetch_ready st1bBi (by decide +kernel) rfl H reach
  rw [← eq] at dec
  rcases gb10_st1bBi_abort_memory q sX sel ready phase inv.1.1.2.1.2 (sve_fetch_match H reach matched)
    ram access inv z dec with same | ⟨kind,x,word,fault⟩
  · exact .inl (last.trans (same.trans hm))
  · exact .inr ⟨kind,x,word.trans eq,fault⟩

end IsaWitness.Chip.GB10
end
