/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.S.FinishControl
public import IsaWitness.Release.Export.SveV1.V.Fetch
public import IsaWitness.Release.Export.SveV1.V.Trap
public import IsaWitness.Release.Export.SveV1.V.Base
public import IsaWitness.Release.Export.L6SveSp
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3DcKit
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3WriteP
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.SveV1
open Leak Leak.TypedMem
open IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.Cycle.Proof.L6.L3A
set_option autoImplicit false
open Bytes
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

attribute [local instance] stepSupplier

theorem storeRawControl {sX s : State} {p vl : Nat} (mask : BitVec p) (src : BitVec vl)
    (width n : Nat) (addr : Int → BitVec 64) (tag : Bool) (seed : AccessDescriptor)
    (ram : DataMemoryBacked sX) (inv : ExecInvW [] sX s)
    (memory : Mem.Store.MemPremises sX) :
    let acc := accSVEV2 .MemOp_STORE false true tag seed s.regs
    let res := (store mask src width n addr acc).run s
    (∃ t, res = .ok () t ∧ t.regs = s.regs) ∨
    ∃ t va, res = .error (.User (.Error_ExceptionTaken ())) t ∧
      SveAbortTrace va acc s.regs t ∧ Register.SPESampleInFlight.get t.regs = false := by
  intro acc res
  obtain ⟨el, ns, tx⟩ := accFixed_of_execInvW' inv (acc := acc) (.inl rfl) (.inl rfl) (.inl rfl)
  have plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false :=
    ⟨tx, rfl, rfl, rfl, rfl, rfl⟩
  have passFrame {ids : List Nat} {y : State} :=
    storePassAt (ids := ids) (t := y) (va := fun i => addr i)
    (src := fun i => lowByte src width i) (s := s) (acc := acc)
    (W := []) (sX := sX) rfl rfl el ns plain ram inv memory
  rcases storeFold mask src width n addr acc s with ⟨t, fold, ok⟩ | ⟨done, i, e, t, fold, err⟩
  · exact .inl ⟨t, ok, (passFrame fold).2⟩
  obtain ⟨u, pre, last⟩ := fold.beforeFault
  obtain ⟨iu, regs⟩ := passFrame pre
  change Mem_set (addr i) 1 acc (lowByte src width i) u = .error e t at last
  rcases storeByteControl (va := addr i) (lowByte src width i) rfl rfl el ns plain ram iu
      memory with ⟨_, ok, _⟩ | ⟨_, abort, trace, idle⟩
  · rw [ok] at last
    cases last
  rw [abort] at last
  cases last
  rw [regs] at trace
  exact .inr ⟨_, _, err, trace, idle⟩

end IsaWitness.Std.SveV1
