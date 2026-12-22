/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.MemReadPProofWH
public import IsaWitness.ModelIface.Step.Export.TwoRunMemReadUnalignedWH

/-! Unaligned scalar and pair loads. Subsequent byte reads may change
their alignment flag according to a shared architectural choice. -/
public section
namespace IsaWitness.Release.TwoRun.UnalignedRead
export IsaWitness.ModelIface.Step.TwoRun.MemReadPPairWH.Crossing (LaneReady ReadyN Ready pair Backed4 Ready4 scalar4)
end IsaWitness.Release.TwoRun.UnalignedRead

namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store IsaWitness.Std.Leak
open IsaWitness.Forms.TwoRun IsaWitness.ModelIface.Step.TwoRun
open IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open IsaWitness.ModelIface.Step.TwoRun.MemWritePairWH
open IsaWitness.ModelIface.Step.TwoRun.MemReadPPairWH.Crossing
set_option autoImplicit false

/-- Normal RAM at each byte, for either value of the alignment attribute. -/
@[expose] def PairByteScope (va : BitVec 64) (acc : AccessDescriptor) (s : State) : Prop :=
  ∀ i < 16, ∀ flag : Bool, let addr := va + BitVec.ofNat 64 i
    ∃ c, InScope s addr acc c ∧
      ∀ alt ∈ (translate c (memOf s) (accessOf acc flag) addr).alts,
        ∃ pa a g p, alt.outcome = .ok pa a g p ∧
          isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
          ((applyUpdate c.ee s.mem alt.update).get? pa).isSome

/-- Unaligned 64-bit pair load under the same low relation as aligned pair loads.
The byte scope need only hold at the original register file, including after updates. -/
theorem memReadP_spairAtE_unalignedWH {pub : List Loc} {pubMem : Nat → Prop}
    {inv : Regs → Prop} {sinv : State → Prop}
    (hready : ∀ s, sinv s → LoadReady pubMem s)
    (hwalk : ∀ s₁ s₂, SLow ⟨{ pub := pub, pubMem := pubMem, inv := inv }, sinv⟩ s₁ s₂ →
      WalkRegsEqHDE s₁.regs s₂.regs)
    (hYeq : ∀ s t : State, t.regs = s.regs → t.mem = s.mem → sinv s → sinv t)
    (hYup : ∀ (s : State) (va : BitVec 64) (c : Cfg) (acc : Access) (alt : Alt),
      sinv s → cfgAt s va = some c → acc.write = false →
      alt ∈ (translate c (memOf s) acc va).alts →
      sinv { s with mem := applyUpdate c.ee s.mem alt.update })
    (va : BitVec 64) (tag : Bool) (acc : AccessDescriptor)
    (hacc : ∃ D r, acc = Mem.accGPR0 .MemOp_LOAD false false tag D r ∧ AccRegsOk r)
    {s₁ s₂ : State}
    (hs : SLow ⟨{ pub := pub, pubMem := pubMem, inv := inv }, sinv⟩ s₁ s₂)
    (mis : va.toNat % 8 ≠ 0)
    (scope : ∀ s, sinv s → (s.regs = s₁.regs ∨ s.regs = s₂.regs) → PairByteScope va acc s) :
    SPairAtE eraseValue (FaultPostRel pubMem)
      ⟨{ pub := pub, pubMem := pubMem, inv := inv }, sinv⟩
      (fun _ _ => True)
      (Call.mem (Mem.Call.readP va 16 acc true)).run
      (Call.mem (Mem.Call.readP va 16 acc true)).run s₁ s₂ := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  obtain ⟨D,r,rfl,_⟩ := hacc
  let ac := Mem.accGPR0 .MemOp_LOAD false false tag D r
  obtain ⟨data,gpr⟩ := accGPR0_load_dataLoadAcc tag D r
  have controls (s : State) (h : sinv s) : Controls s := by
    have a := hready s h
    exact ⟨a.el20,a.mde,a.hde,a.tlbOff,a.rmeOff,a.memPrem⟩
  have rel : Related pubMem s₁ s₂ := ⟨controls _ hs.2.1, controls _ hs.2.2,
    hwalk _ _ hs, hs.1.choice, hs.1.occ, hs.1.mem⟩
  let P := fun s : State => sinv s ∧ (s.regs = s₁.regs ∨ s.regs = s₂.regs)
  have ready : Ready pubMem P va ac := by
    constructor
    · intro s t h f
      exact ⟨hYeq s t f.1 f.2.1 h.1,by rw [f.1]; exact h.2⟩
    · intro s h i hi flag
      obtain ⟨c,I,k⟩ := scope s h.1 h.2 i hi flag
      refine ⟨c,I,(hready _ h.1).tables _ c _ I.cfg,?_⟩
      intro alt ha
      obtain ⟨pa,a,g,p,e,m,b,back⟩ := k alt ha
      refine ⟨pa,a,g,p,e,?_,b,?_,?_⟩
      · intro j hj; rw [show j = 0 by omega,Nat.add_zero]; exact m
      · intro j hj; rw [show j = 0 by omega,Nat.add_zero]; exact back
      · intro t rt mt
        exact ⟨hYeq { s with mem := applyUpdate c.ee s.mem alt.update } t rt mt
          (hYup s _ c _ alt h.1 I.cfg data.write ha),by rw [rt]; exact h.2⟩
  obtain ⟨a,x,b,y,hx,hy,rx,ry,h,px,qy,e⟩ :=
    pair rel ready ready ⟨hs.2.1,.inl rfl⟩ ⟨hs.2.2,.inr rfl⟩ data gpr rfl mis
  show SResRelE eraseValue (FaultPostRel pubMem) _ (fun _ _ => True) s₁ s₂
    (Mem_read__1 va 16 ac true s₁) (Mem_read__1 va 16 ac true s₂)
  rw [hx,hy]
  exact ⟨trivial,e,⟨⟨rx ▸ ry ▸ hs.1.regs,h.choice,h.counters,h.mem,
    rx ▸ hs.1.inv,ry ▸ hs.1.inv'⟩,px.1,qy.1⟩⟩

end IsaWitness.Release.TwoRun
end
