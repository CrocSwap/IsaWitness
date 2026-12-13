/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.FieldReadyBtiStep.Defs
import IsaWitness.ModelIface.Step.Kit.FieldReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.BtiStep
set_option autoImplicit false

namespace IsaWitness.Std.FieldReadyBtiStep

-- CORE: pre-EndOfDecode choice sites can depend on the encoded fields.
variable {F : Type}

theorem covers (f : Form) (E : ExecSpec F) (sites : F → List Nat) (s : State)
    (ready : UserReady f s) :
    ∃ c ∈ cases E f.seeIndex sites, c.ctx.Holds s.regs := by
  obtain ⟨c, member, holds⟩ := BtiStep.covers f E f.seeIndex [] s ready
  rcases List.mem_cons.mp member with rfl | member
  · exact ⟨_, List.mem_cons_self, holds⟩
  rcases List.mem_cons.mp member with rfl | member
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, holds⟩
  cases member

theorem sat (f : Form) (E : ExecSpec F) (sites : F → List Nat)
    (witness : ∀ c ∈ BtiStep.cases E f.seeIndex [], ∃ s : State, UserReady f s ∧ c.ctx.Holds s.regs)
        :
    ∀ c ∈ cases E f.seeIndex sites, ∃ s : State, UserReady f s ∧ c.ctx.Holds s.regs := by
  intro c member
  rcases List.mem_cons.mp member with rfl | member
  · exact witness (caseOff E f.seeIndex []) List.mem_cons_self
  rcases List.mem_cons.mp member with rfl | member
  · exact witness (caseOn E f.seeIndex []) (List.mem_cons_of_mem _ List.mem_cons_self)
  cases member

theorem reads_ok (E : ExecSpec F) (see : Int) (sites : F → List Nat) :
    ∀ c ∈ cases E see sites, ∀ (real : Type) [SailReal real] (x : F), (c.prog real x).Reads E.reads
        :=
      by
  intro c member real _ x
  rcases List.mem_cons.mp member with rfl | member
  · exact BtiStep.reads_ok E see (sites x) _ List.mem_cons_self real x
  rcases List.mem_cons.mp member with rfl | member
  · exact BtiStep.reads_ok E see (sites x) _ (List.mem_cons_of_mem _ List.mem_cons_self) real x
  cases member

@[expose]
noncomputable def spec {f : Form} (E : ExecSpec F) (sites : F → List Nat) (enc : F → BitVec 32)
    (em : ∀ x, enc x &&& f.mask = f.value) (ei : Function.Injective enc)
    (eo : ∀ w, w &&& f.mask = f.value → (∀ c ∈ f.reserved, w &&& c.1 ≠ c.2) → ∃ x, enc x = w)
    (witness : ∀ c ∈ BtiStep.cases E f.seeIndex [], ∃ s : State, UserReady f s ∧ c.ctx.Holds s.regs)
        :
    FormSpec f where
  Fields := F
  encode := enc
  encode_mask := em
  encode_inj := ei
  encode_onto := eo
  cases := cases E f.seeIndex sites
  sat := sat f E sites witness
  covers := covers f E sites
  reads := E.reads
  reads_ok := reads_ok E f.seeIndex sites

theorem spec_step {f : Form} {E : ExecSpec F} {sites : F → List Nat} {enc : F → BitVec 32}
    {em ei eo witness} {body : F → SailM Unit} (hdec : DecodeEq enc body f sites)
    (hexec : ReadyBtiStep.ExecEq body E) : StepTheorem (spec (f := f) E sites enc em ei eo witness)
        := by
  intro c member real _ x pc s ready ctx
  have hd : RangedBtiStep.DecodeEq (fun (_ : Unit) => enc x) (fun _ => body x) f (sites x) :=
    fun real _ _ pc s ready => hdec real x pc s ready
  have he : ReadyBtiStep.ExecEq (fun _ => body x) (atFields E x) := fun _ u cfg => hexec x u cfg
  rcases List.mem_cons.mp member with rfl | member
  · exact ReadyBtiStep.step_off hd he real () pc s ready ctx
  rcases List.mem_cons.mp member with rfl | member
  · exact ReadyBtiStep.step_on hd he real () pc s ready ctx
  cases member

end IsaWitness.Std.FieldReadyBtiStep
