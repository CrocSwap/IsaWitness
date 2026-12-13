/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.LoadStore.SIMDSingleStructure
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdStructureNoME

public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdStructureNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView IsaWitness.Std.Regime

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

def singleStructureSize {load : Bool} (format : SingleStructureFormat load) : StructureSize :=
  match format with
  | .lane width _ => ⟨true, width⟩
  | .replicate sz => sz

def singleStructureIndex {load : Bool} (format : SingleStructureFormat load) : Nat :=
  match format with
  | .lane _ index => index.val
  | .replicate _ => 0

theorem singleStructureTransfer_noME (load : Bool) (format : SingleStructureFormat load)
    (rt : Fin 32) (base : BitVec 64) (acc : AccessDescriptor) (finish : BitVec 64 → Prog)
    (s : State) (memory : StructureLaneOutcome (singleStructureSize format) load base acc
      (singleStructureIndex format) rt s (fun _ => True))
    (returns : ∀ stride t, ∃ u, (finish stride).run t = .ok () u) :
    NoME (transferProg load format rt base acc finish).run s ∧
      NoSee ((transferProg load format rt base acc finish).run s) := by
  apply noME_noSee_of_checked
  cases format with
  | lane width index =>
    let sz : StructureSize := ⟨true, width⟩
    let tail := finish (BitVec.ofNat 64 width.bytes)
    have frame : ∀ t u : State, True → u.mem = t.mem →
        withoutVectorRegs u.regs = withoutVectorRegs t.regs → True := fun _ _ _ _ _ => trivial
    have access : StructureLaneOutcome sz load (base + 0#64) acc index.val rt s (fun _ => True) :=
      by
      rw [BitVec.add_zero]
      exact memory
    have checked := structureElement_checked sz load base acc index.val (0#64, rt) (fun _ => tail) s
      (fun _ => True) access frame (fun t _ => by
        obtain ⟨u, done⟩ := returns (BitVec.ofNat 64 width.bytes) t
        exact checkedOfOk done)
    simpa only [elementProg, BitVec.add_zero, transferProg] using checked
  | replicate sz =>
    simp only [StructureLaneOutcome, ite_true, singleStructureSize] at memory
    change Checked (((Mem_read base sz.lane.bytes acc) >>= fun lane =>
      ((SimdReg.writeV rt (fun _ => repeatedLane sz lane)).thenProg
        (finish (BitVec.ofNat 64 sz.lane.bytes))).run) s)
    rcases memory with ⟨value, t, read, _⟩ | ⟨t, fault⟩
    · obtain ⟨u, written, _, _⟩ := vectorWriter_frame rt (fun _ => repeatedLane sz value) t
      obtain ⟨final, done⟩ := returns (BitVec.ofNat 64 sz.lane.bytes) u
      exact checkedOfOk (value := ()) (state := final) (by
        rw [bind_okS read, Prog.thenProg_run, bind_okS written]
        exact done)
    · exact checkedOfTaken (state := t) (by simp only [Bind.bind, EStateM.bind, fault])

end IsaWitness.Std.UserView.Decode

end
