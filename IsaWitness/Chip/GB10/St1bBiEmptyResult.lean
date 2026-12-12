/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiPatternResult
import all IsaWitness.Chip.GB10.St1bInactiveWalk
import IsaWitness.Std.Forms.Sve.St1bBi.Access
public import IsaWitness.Chip.GB10.SvePatternFrame
public import IsaWitness.Chip.GB10.SvePatternNext
import all IsaWitness.Chip.GB10.SveFetchRegisters
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.UserView.UserView.ReleaseSetupFrameDefs
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.UserView.Cycle.Internal.CycleStmt
import all IsaWitness.Std.Arch.Fetch.FetchStmt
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

/-- With no active elements, even a nonzero predicate with ignored
bits set causes no store. Only the instruction fetch update remains. -/
theorem gb10_st1bBi_empty_result {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& st1bBi.mask = st1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    cycleA64Word s = some w ∧ final.regs._PC = s.regs._PC + 4#64 ∧
    final.regs.gpr = s.regs.gpr ∧ final.regs._P = s.regs._P ∧ final.regs._Z = s.regs._Z ∧
    ∀ x : Fields, encode x = w →
      Mask.anyActive (pValue (pg x) (St1bBiRegistry.predicateSize (SimdLength.lengthAt s.regs).toNat) s.regs)
        (width x) = false →
      ∃ pa u, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,u) ∧
        final.mem = applyUpdate c.ee s.mem u := by
  obtain ⟨obs,pc,gpr,pred,vec,x,_,_,t,y,_,_,pa,u,word,_,_,tr,ym,_,_,mem,walk⟩ :=
    gb10_st1bBi_pattern_result H matched aligned view hit ok user
  refine ⟨obs,pc,gpr,pred,vec,?_⟩
  intro a ha off
  cases encode_inj (word.trans ha.symm)
  let vl := (SimdLength.lengthAt s.regs).toNat
  let m := pValue (pg x) (St1bBiRegistry.predicateSize vl) s.regs
  have empty : ((List.range' 0 (lanes x vl)).filter fun i : Nat => Mask.active m (width x) i) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    obtain ⟨bound,active⟩ := List.mem_filter.mp hi
    have lt : i < lanes x vl := by simpa using (List.mem_range'_1.mp bound).2
    have inactive := sve_inactive_mask m (width x) off i (by
      exact Nat.lt_of_lt_of_eq lt (scan_length vl (width x) (width_valid x)))
    exact Bool.false_ne_true (inactive.symm.trans active)
  dsimp only at walk
  rw [empty] at walk
  cases walk
  exact ⟨pa,u,tr,mem.trans ym⟩

end IsaWitness.Chip.GB10
end
