/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Instruction.Atomic.Synthetic.Fetch
public import IsaWitness.Release.TwoRun.CycleFetchPairDefs
import IsaWitness.ModelIface.Core.Export.ModelFacts

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (config)
open IsaWitness.ModelIface.Step.TwoRun (fetchInstrRegs)
open IsaWitness.Release.Instruction.Atomic.Synthetic
open IsaWitness.Release.TwoRun (FetchReady)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

private theorem unchanged : fetchInstrRegs st.regs none = st.regs := by
  have h1 : Register.BTypeCompatible.set false st.regs = st.regs := rfl
  have h2 : Register.__InstructionStep.set false st.regs = st.regs :=
    LocAlg.copy_self (.bBool .__InstructionStep) st.regs
  change Register.__InstructionStep.set false
    (Register.BTypeCompatible.set false st.regs) = st.regs
  rw [h1, h2]

private noncomputable def acc := (ifetchAcc st).get (by decide +kernel)

private theorem scope : InScope st 0#64 acc config := by
  obtain ⟨c, a, h, _⟩ := mappedFetch
  have hi : InScope st 0#64 a c := by cases h.tr <;> assumption
  have hc : config = c := Option.some.inj hi.cfg
  have ha : acc = a := Option.some.inj h.hacc
  rw [ha, hc]
  exact hi

private theorem phase (s : State) (h : fetchInstrRegs s.regs none = s.regs) :
    {s with regs := fetchInstrRegs s.regs none} = s := by rw [h]

private def good (o : Option (Nat × Option LeafUpdate)) : Bool :=
  match o with
  | some (p, none) => p == 0x20000
  | _ => false

private theorem result : okResult (translate config byte fetchAccess 0#64) =
    some (0x20000, none) := by
  have h : good (okResult (translate config byte fetchAccess 0#64)) = true := by decide +kernel
  unfold good at h
  split at h
  · rename_i p e
    rw [e, beq_iff_eq.mp h]
  · cases h

theorem pairedReady : FetchReady (fun _ => True) st := by
  refine ⟨?_, rfl, rfl, rfl, user.noAArch32Above, user.securityEncoding, rfl,
    ?_, ?_, ?_, rfl, ?_, ?_, fun _ _ _ _ _ _ _ _ => trivial,
    acc, config, 0x20000, none, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [phase st unchanged, show st.regs._PC = 0#64 from rfl]
    exact scope
  · rw [mem, show st.regs._PC = 0#64 from rfl]
    exact result
  · intro i hi
    have h := backed (0x20000 + i) (by omega)
    exact ⟨h.2, trivial, h.1⟩

end IsaWitness.Release.Export.InstructionFacts.TwoRun
