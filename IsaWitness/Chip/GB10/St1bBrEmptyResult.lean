/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBrPatternResult
import IsaWitness.Std.Forms.Sve.Bytes.StoreCompleted
import IsaWitness.Std.Forms.Sve.St1bBr.Access
import IsaWitness.Chip.GB10.St1bInactiveWalk
import all IsaWitness.Std.Base.Run.Defs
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

/-- With no active lanes ST1B BR changes memory only through instruction fetch. -/
theorem gb10_st1bBr_empty_result {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& st1bBr.mask = st1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0)
    (x : Fields) (word : encode x = w)
    (empty : Mask.anyActive
      (pValue (pg x) (Sail.Int.toNatChecked (Int.ediv (SimdLength.lengthAt s.regs).toNat 8)) s.regs)
      (width x) = false) :
    cycleA64Word s = some w ∧ final.regs._PC = s.regs._PC + 4#64 ∧
    final.regs.gpr = s.regs.gpr ∧ final.regs._P = s.regs._P ∧ final.regs._Z = s.regs._Z ∧
    ∃ pa update, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,update) ∧
      final.mem = applyUpdate c.ee s.mem update := by
  obtain ⟨obs,pc,g,p,z,a,_,_,t,y,_,accW,pa,update,eq,_,_,_,tr,ym,_,_,tm,done⟩ :=
    gb10_st1bBr_pattern_result H matched aligned view hit ok user
  cases encode_inj (eq.trans word.symm)
  refine ⟨obs,pc,g,p,z,pa,update,tr,tm.trans ?_⟩
  have ran := (store_completed _ _ _ _ _ accW y t).mpr done
  rw [lanes,sve_inactive_store _ _ _ _ _ (width_valid _) empty,Prog.run_done] at ran
  cases ran
  exact ym

end IsaWitness.Chip.GB10
end
