/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Interface.SveV1.J
import IsaWitness.Base.Export.SveV1.R
import IsaWitness.ModelIface.Decode.Export.SveV1.R

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- Phase-zero join. Only the per-family proofs are inputs to the word result. -/
theorem programFactsOfFamilies {inv : Inventory} (reg : RegFacts inv) (mem : ByteFacts inv) :
    ∀ k, ProgramFacts (inv k)
  | .cntb => reg.cntb
  | .dup => reg.dup
  | .ptrue => reg.ptrue
  | .whilelo => reg.whilelo
  | .ld1bBr => mem.ldBr
  | .ld1bBi => mem.ldBi
  | .st1bBr => mem.stBr
  | .st1bBi => mem.stBi

theorem ProgramFacts.word {k : DeltaKey} {p : Program k} (facts : ProgramFacts p)
    {w : BitVec 32} {s : State} (hit : w &&& k.desc.mask = k.desc.value) (ready : Ready k s) :
    WordResult p w s := by
  obtain ⟨x, hx⟩ := facts.onto w hit
  obtain ⟨c, hc, ctx⟩ := facts.covers s ready
  refine ⟨x, hx, fun y hy => facts.inj (hy.trans hx.symm), c, hc, ctx, ?_⟩
  intro real inst pc
  rw [← hx]
  exact facts.step c hc real x pc s ready ctx

theorem wordOfFamilies {inv : Inventory} (reg : RegFacts inv) (mem : ByteFacts inv)
    {k : DeltaKey} {w : BitVec 32} {s : State}
    (hit : w &&& k.desc.mask = k.desc.value) (ready : Ready k s) :
    WordResult (inv k) w s :=
  (programFactsOfFamilies reg mem k).word hit ready

theorem maskOfSelection {k : DeltaKey} {w : BitVec 32} {floor : Option Int}
    (h : select w floor = some (.extra k)) : w &&& k.desc.mask = k.desc.value := by
  have activeHit := List.find?_some (select_extra.mp h).2
  exact eq_of_beq ((Bool.and_eq_true _ _).mp activeHit).1

theorem wordOfSelection {inv : Inventory} (reg : RegFacts inv) (mem : ByteFacts inv)
    {k : DeltaKey} {w : BitVec 32} {floor : Option Int} {s : State}
    (h : select w floor = some (.extra k)) (ready : Ready k s) :
    WordResult (inv k) w s :=
  wordOfFamilies reg mem (maskOfSelection h) ready

/-- Pilot joins selection to the actual model decoder without a route premise. -/
theorem selectedCntb {w : BitVec 32} {floor : Option Int}
    (h : select w floor = some (.extra .cntb)) :
    IsaWitness.ModelIface.Decode.Binding w 1346
      (IsaWitness.ModelIface.Decode.SveV1.handler w .cntb) :=
  IsaWitness.ModelIface.Decode.SveV1.cntb_route w (maskOfSelection h)

end IsaWitness.Std.SveV1
