/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bIdleWrite
import all IsaWitness.Chip.GB10.Ld1bBiFinishFrame
import all IsaWitness.Std.Forms.Sve.Bytes.Walk
import all IsaWitness.Std.Forms.Sve.Bytes.Load
public import IsaWitness.Chip.GB10.Ld1bBiFinishBase
public import IsaWitness.Chip.GB10.SveBaseOutcome
public import IsaWitness.Chip.GB10.Ld1bBiEmptyWalk
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
public import IsaWitness.Chip.GB10.Ld1bEmptyWalk
public import IsaWitness.Chip.GB10.SveEmptyMask
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.VectorCycleReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Chip.GB10.Ld1bRegistryLoad
public import IsaWitness.Std.UserView.Leak.Internal.Leak.SveTracePrefix
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Ld1bBiProgram
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup
public import IsaWitness.Chip.GB10.Ld1bRegistryGate
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.ReadRun
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Kit.Memory.Internal.AccDescSVEAll
import all IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Std.Base.Schema.Defs
import IsaWitness.Std.Base.Draw

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ld1bBi
open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength IsaWitness.Std.SimdAccess
open IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10.Ld1bRegistry
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.Leak

open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip

private theorem idle_walk_zero {vl p : Nat} (dst : Fin 32) (n k : Nat) (addr : Int → BitVec 64) (acc : AccessDescriptor) (b : BitVec 8 × BitVec vl)
    (off : ∀ i ∈ List.range' k n, Mask.active (0 : BitVec p) 8 i = false) :
    walk (loadStep (0 : BitVec p) addr acc) (fun r => Write.writeZ dst r.2) n k b =
      Write.writeZ dst ((List.range' k n).foldl (fun r i => Fill.put i 0#8 r) b.2) := by
  induction n generalizing k b with
  | zero => rfl
  | succ n ih =>
    rw [List.range'] at off
    rw [walk,loadStep,ite_eq_right (by rw [off k (by simp)]; decide),List.range',List.foldl_cons]
    exact ih (k+1) _ (fun i hi => off i (List.mem_cons_of_mem _ hi))

public theorem idle_effect (x : Fields) (vl : Nat) (hv : vl ≤ 2048) (bytes : vl % 8 = 0)
    (s : State) (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs)
    (mask : pValue (pg x) (predicateSize vl) s.regs = 0) (z : State)
    (ran : (finish x vl).run s = .ok () z) :
    z.regs._Z[zt x].extractLsb' 0 vl = 0 ∧ z.mem = s.mem := by
  let m := (0 : BitVec (predicateSize vl))
  obtain ⟨u,b,i,d,acc,ur,um,_,eq⟩ := finish_base x vl s m mask
  let k := transfer x m i d acc
  rw [show Mask.anyActive m 8 = false from sve_anyActive_zero _ 8] at eq
  obtain ⟨v,_,vm,_,ok⟩ := base_ok x.rn false (k b) (.peek (Bytes.base x.rn) k)
    u (Decode.cycleExecReady_sameRegs ur phase) (ur.symm ▸ matched) (eq.symm.trans ran)
  change (k b).run v = .ok () z at ok
  have covers : vl ≤ 8 * predicateSize vl := by
    change vl ≤ 8 * Sail.Int.toNatChecked ((vl : Int) / 8)
    unfold Sail.Int.toNatChecked
    split <;> omega
  unfold k transfer m load at ok
  rw [idle_walk_zero (p := predicateSize vl) _ _ _ _ _ _ (fun j _ => sve_active_zero _ 8 j),
    clear_all _ _ covers] at ok
  obtain ⟨t,wt,tm,zero⟩ := write_idle v (zt x) vl hv
  cases wt.symm.trans ok
  exact ⟨zero,tm.trans (vm.trans um)⟩

end IsaWitness.Chip.GB10.Ld1bRegistry
