# SPDX-License-Identifier: Apache-2.0
"""Emit the full-selector witness for a system instruction with a check and a dispatch call."""


ENCODING_HELPERS = ("encode_mask", "encode_inj", "encode_onto")


def full_witness(check, dispatch, enter_body):
    return f"""
/-- The decoder's access check and dispatch, for every selector. -/
private def fullExec : BtiStep.ExecSpec Fields :=
  beforeCall (fun x => .sys ({check}))
    (callBody (fun x => .sys ({dispatch})))

def fullBody (bti : Bool) (x : Fields) : Prog :=
  EodCases.eodW bti (fullExec.prog x)

private theorem fullBody_reads (b : Bool) (x : Fields) : (fullBody b x).Reads BtiStep.btiReads :=
  EodCases.eodW_reads (fun _ h => h) b (fullExec.prog_reads x)

private theorem fullExec_run (x : Fields) (s : State) :
    (fullExec.prog x).run s = (do access x; execute x : SailM Unit) s := by
  unfold fullExec
  rw [beforeCall_run]
  have h (t : State) : ((callBody (fun x : Fields => .sys ({dispatch}))).prog x).run t =
      execute x t := by
    rw [callBody_run]
    rfl
  simp only [bind, EStateM.bind, h]
  rfl

private theorem fullDecodeEq : EodCases.DecodeEq form encode fullBody [] := by
  intro b real _ x pc s ready hb
  {enter_body}
  let atDecode : State := {{ s with regs := Register.SEE.set form.seeIndex s.regs }}
  exact EodCases.eod_bind b (do access x; execute x) (fullExec.prog x) atDecode
    hb ready.aarch64 ready.aa64el0 (fullExec_run x atDecode).symm

@[expose] noncomputable def fullSpec : FormSpec form :=
  EodCases.spec fullBody [] BtiStep.btiReads (by exact fullBody_reads) encode encode_mask encode_inj
    (fun w hw _ => encode_onto w hw) (by decide) rfl

theorem fullStep : StepTheorem fullSpec := EodCases.spec_step fullDecodeEq

@[expose] noncomputable def fullEffects : FormEffects fullSpec where
  writes := [.bInt .SEE]
  writes_ok := by effects_cases
  calls := [.branchTargetException, .sys]
  calls_ok := by effects_cases
  choices := []
  choices_ok := by effects_cases
  raises := false
  raises_ok := by intro _; effects_cases

@[expose] noncomputable def fullWitness : FormWitness form :=
  ⟨fullSpec, fullStep, fullEffects⟩

#isaw_lint fullSpec
#print axioms fullStep
"""



def witness_section(*families):
    """Expose the witness records and leave their executable helpers sealed."""
    sections = "\n".join(f"namespace {name}\n{witness}end {name}" for name, witness in families)
    return f"""
end

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
set_option autoImplicit false

namespace IsaWitness.Std.Forms.System

{sections}

end IsaWitness.Std.Forms.System
"""
