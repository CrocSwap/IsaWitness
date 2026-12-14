/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.P

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1
open IsaWitness.Forms.Impl.Forms.Sve IsaWitness.ModelIface.Model
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

/-- Restriction of the inventory to its four register programs. -/
def registerLookup : (k : DeltaKey) → Option (Program k)
  | .cntb => some Cntb.program
  | .dup => some Dup.program
  | .ptrue => some Ptrue.program
  | .whilelo => some Whilelo.program
  | _ => none

theorem registerLookup_eq {k : DeltaKey} {p : Program k} (hit : registerLookup k = some p)
    (bytes : BytePrograms) : inventory bytes k = p := by
  cases k <;> simp [registerLookup] at hit <;> exact hit

/-- DrawsSafe is the structural ProgUndefSafe predicate with the frame argument removed
from setRegs. All branches, including unexecuted arms of tests, are checked. -/
structure RegisterDraws (k : DeltaKey) (w : BitVec 32) : Prop where
  selected : select w (some (-1)) = some (.extra k)
  casesSafe : ∀ p, registerLookup k = some p → p.Every Prog.DrawsSafe
  witness : ∃ p, registerLookup k = some p ∧ ∃ c ∈ p.cases, ∃ x, p.encode x = w ∧
    (∀ (real : Type) [SailReal real], (c.prog real x).DrawsSafe) ∧
    ∃ s, Ready k s ∧ c.ctx.Holds s.regs ∧ WordResult p w s

private theorem ofProgram {k : DeltaKey} {p : Program k} (facts : ProgramFacts p)
    (hit : registerLookup k = some p) (x : p.Fields) {w : BitVec 32} (enc : p.encode x = w)
    (sel : select w (some (-1)) = some (.extra k)) (nonempty : p.cases ≠ []) :
    RegisterDraws k w := by
  refine ⟨sel, ?_, ?_⟩
  · intro q h
    obtain rfl := Option.some.inj (hit.symm.trans h)
    exact facts.draws
  · obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil p.cases nonempty
    obtain ⟨s, ready, ctx⟩ := facts.sat c hc
    exact ⟨p, hit, c, hc, x, enc, fun real inst => facts.draws c hc real x,
      s, ready, ctx, facts.word (maskOfSelection sel) ready⟩

theorem cntbDraws : RegisterDraws .cntb 0x0420e3e0#32 :=
  ofProgram cntbFacts rfl ⟨0, 31, 0⟩ rfl rfl (by intro h; contradiction)

theorem dupDraws : RegisterDraws .dup 0x05203800#32 :=
  ofProgram dupFacts rfl ⟨0, 0, 0⟩ rfl rfl (by intro h; contradiction)

theorem ptrueDraws : RegisterDraws .ptrue 0x25d8e3e0#32 :=
  ofProgram ptrueFacts rfl ⟨3, 31, 0⟩ rfl rfl (by intro h; contradiction)

theorem whileloDraws : RegisterDraws .whilelo 0x25200c00#32 :=
  ofProgram whileloFacts rfl ⟨0, 0, 0, 0, 0⟩ rfl rfl (by intro h; contradiction)

end IsaWitness.Std.SveV1
