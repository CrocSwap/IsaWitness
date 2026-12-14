/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Proof.SveV1.B.Effects
public import IsaWitness.Forms.Proof.SveV1.P.Cases

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1
open IsaWitness.Forms.Impl.Forms.Sve IsaWitness.ModelIface.Model
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

/-- Total inventory lookup is indexed by the selected delta key. -/
structure ByteDraws (k : DeltaKey) (w : BitVec 32) : Prop where
  selected : select w (some (-1)) = some (.extra k)
  casesSafe : (inventory bytePrograms k).Every Prog.DrawsSafe
  lookupSafe : ∀ p, inventory bytePrograms k = p → p.Every Prog.DrawsSafe
  witness : ∃ p, inventory bytePrograms k = p ∧ ∃ c ∈ p.cases, ∃ x, p.encode x = w ∧
    (∀ (real : Type) [SailReal real], (c.prog real x).DrawsSafe) ∧
    ∃ s, Ready k s ∧ c.ctx.Holds s.regs

private theorem ofByte {k : DeltaKey} (p : Program k) (hit : inventory bytePrograms k = p)
    (safe : p.Every Prog.DrawsSafe) (sat : ∀ c ∈ p.cases, ∃ s, Ready k s ∧ c.ctx.Holds s.regs)
    (x : p.Fields) {w : BitVec 32} (enc : p.encode x = w)
    (sel : select w (some (-1)) = some (.extra k)) (nonempty : p.cases ≠ []) :
    ByteDraws k w := by
  obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ nonempty
  subst p
  exact ⟨sel,safe,fun _ eq => eq ▸ safe,_,rfl,c,hc,x,enc,fun r _ => safe c hc r x,sat c hc⟩

theorem ld1bBiDraws : ByteDraws .ld1bBi 0xa400a000#32 :=
  ofByte Ld1bBi.program rfl (fun c hc r _ x => (Ld1bBi.allEffects c hc r x).draws)
    (sat .ld1bBi Ld1bBi.body []) ⟨0,0,0,0⟩ rfl rfl (by intro h; contradiction)

theorem ld1bBrDraws : ByteDraws .ld1bBr 0xa4004000#32 :=
  ofByte Ld1bBr.program rfl (fun c hc r _ x => (Ld1bBr.allEffects c hc r x).draws)
    (sat .ld1bBr Ld1bBr.body []) ⟨0,0,0,0⟩ rfl rfl (by intro h; contradiction)

theorem st1bBiDraws : ByteDraws .st1bBi 0xe400e000#32 :=
  ofByte St1bBi.program rfl (fun c hc r _ x => (St1bBi.allEffects c hc r x).draws)
    (sat .st1bBi St1bBi.body []) ⟨0,0,0,0,0⟩ rfl rfl (by intro h; contradiction)

theorem st1bBrDraws : ByteDraws .st1bBr 0xe4004000#32 :=
  ofByte St1bBr.program rfl (fun c hc r _ x => (St1bBr.allEffects c hc r x).draws)
    (sat .st1bBr St1bBr.body []) ⟨0,0,0,0,0⟩ rfl rfl (by intro h; contradiction)

end IsaWitness.Std.SveV1
