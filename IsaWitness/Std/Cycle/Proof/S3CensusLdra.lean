/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull
public import Std.Data.ExtHashMap.Basic
public import IsaWitness.Std.Kit.Tools.ProjectionFrame
public import IsaWitness.Std.Kit.Memory.Defs.Security
public import IsaWitness.Std.Kit.Memory.Defs.AccDescEL0
import all Std.Data.ExtDHashMap.Basic
import all ArmFull
import all Std.Data.ExtHashMap.Basic
import all IsaWitness.Std.Model.Run
import all IsaWitness.Std.Kit.Tools.ProjectionFrame
public import IsaWitness.Std.Cycle.Proof.S3CallsQLSFrames1
public import IsaWitness.Std.Kit.LoadStore.Ldra.Defs
public import IsaWitness.Std.Cycle.Proof.S3CallArgsLoopKit
public import IsaWitness.Std.Cycle.Proof.S3CensusQ
import all IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Arch.LoadStore.Pair.Defs
public import IsaWitness.Std.Forms.LoadStore.Ldra
import all IsaWitness.Std.Forms.LoadStore.Ldra
import IsaWitness.Std.Cycle.Proof.S3CensusPairBase

/-! Census for LDRA. Both authentication keys preserve the inputs to the load descriptor. -/
namespace IsaWitness.Std.Cycle.Proof.S3CensusLdra
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Kit.Core
open IsaWitness.Std.Cycle.Proof.S3CallsQ
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

source_success_projection_frame authDA_ok_accInputs :
  (fun (a : BitVec 64) => AuthDA a 0#64 true) using accInputs

source_success_projection_frame authDB_ok_accInputs :
  (fun (a : BitVec 64) => AuthDB a 0#64 true) using accInputs

open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.LdstKit
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Cycle.Proof.S3CallArgsAuto IsaWitness.Std.Cycle.Proof.S3CallArgsLoop
variable {G : Regs → Prop}

private theorem noSp (n : BitVec 5) {p : Prog} (h : p.CallArgs ExcArgsOK G) :
    (spCheckIf n p).CallArgs ExcArgsOK G := by
  unfold spCheckIf
  split
  · unfold spCheckProg
    refine .bump (.skip (.test (.call (fun _ _ => trivial) ?_) (Prog.CallArgs.mono (fun _ e => e.1) h)))
    intro _
    refine Prog.CallArgs.mono ?_ h
    rintro _ ⟨_, _, _, ok, _⟩
    exact (dead_sp ok).elim
  · exact h

private theorem authBase (n : BitVec 5) {k : BitVec 64 → Prog}
    (h : ∀ a, (k a).CallArgs ExcArgsOK G) : (ldraBase n k).CallArgs ExcArgsOK G := by
  unfold ldraBase
  split <;> exact .peek fun v => Prog.CallArgs.mono (fun _ e => e.1) (h v)

private theorem read8 (s : State) (a : BitVec 64) (tc : Bool) (seed : AccessDescriptor) :
    ExcArgsOK s (.mem (.read a 8 (accGPR0 .MemOp_LOAD false false tc seed s.regs))) := by
  ca_red; ca_mem

private theorem authOverlap (ov wb : Bool) {k : Bool → Bool → Prog}
    (h : ∀ w u, (k w u).CallArgs ExcArgsOK G) :
    (ldraOverlap ov wb k).CallArgs ExcArgsOK G := by
  unfold ldraOverlap
  split
  · refine .choose fun v => ?_
    split
    · exact .raise
    · exact .raise
    · exact h _ _
    · exact h _ _
  · exact h _ _

private theorem authLoad (key : Bool) (n t : BitVec 5) (off : BitVec 64) (w tc : Bool) :
    (ldraProg n t off key w tc).CallArgs ExcArgsOK G := by
  unfold ldraProg accGPRProg
  refine .bump (.choose fun seed => .skip (.peek fun acc => authOverlap _ _ fun wb u => ?_))
  unfold ldraTail
  refine authBase _ fun b => .call (fun _ _ => trivial) fun a => noSp _ (.call ?_ fun _ => .setRegs (S3CensusPair.wbEnd ..))
  rintro s ⟨p, q, hp, ok, eq⟩
  have hf : accInputs q = accInputs p := by
    cases key
    · exact authDB_ok_accInputs b p a q ok
    · exact authDA_ok_accInputs b p a q ok
  have e : inR p.regs = inR s.regs := by
    rw [← eq]
    exact hf.symm
  refine excArgs_read_transfer (a := a) ?_ e
  rw [← hp.2]
  exact read8 _ _ _ _

open IsaWitness.Std.Forms.LoadStore.Ldra

private theorem body (b : Bool) (x : Fields) : (D b x).CallArgs ExcArgsOK G := by
  unfold D
  exact .test (ca_eod _ (authLoad (keyA x) x.Rn x.Rt (offset x) (wb x) (tc x))) (ca_eod _ .raise)

public theorem qx_LoadStore_Ldra : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Ldra.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True) := by
  intro c hc real _ x
  apply callArgs_partTakenQ
  cases_head hc
  repeat' (rcases hc with _ | ⟨_, hc⟩)
  · exact .setRegs (body false x)
  · exact .setRegs (body true x)
end IsaWitness.Std.Cycle.Proof.S3CensusLdra
