/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export
public import IsaWitness.ModelIface.Decode.Export.FormsStepSimdFp
public import IsaWitness.ModelIface.Core.Export.ModelFacts

/-! # Release.FormsStep.SimdFpPairLdp: `FormData.Step` for 4 SimdFp LDP/LDNP forms (D1062) -/
set_option autoImplicit false

namespace IsaWitness.Release.FormsStep.SimdFpPairLdp
open IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Decode.FormsStep

private theorem bit2_cases (v : BitVec 2) : v = 0#2 ∨ v = 1#2 ∨ v = 2#2 ∨ v = 3#2 := by
  have h : v.toNat = 0 ∨ v.toNat = 1 ∨ v.toNat = 2 ∨ v.toNat = 3 := by omega
  rcases h with h | h | h | h
  · left; exact BitVec.eq_of_toNat_eq h
  · right; left; exact BitVec.eq_of_toNat_eq h
  · right; right; left; exact BitVec.eq_of_toNat_eq h
  · right; right; right; exact BitVec.eq_of_toNat_eq h

private theorem eod_step {f : Form} {F1 F2 : Type} {enc1 : F1 → BitVec 32}
    {enc2 : F2 → BitVec 32} {D1 : Bool → F1 → Prog} {D2 : Bool → F2 → Prog}
    (to1 : F2 → F1)
    (henc : ∀ x, enc2 x = enc1 (to1 x))
    (hD : ∀ b x, D2 b x = D1 b (to1 x))
    (hdec : SimdFpData.EodDecodeEq f enc1 D1) :
    ∀ (c : Case F2), c ∈ Forms.Impl.EodCases.cases D2 f.seeIndex [] →
      ∀ (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
        (x : F2) (pc : Int) (s : State),
        UserReady f s → c.ctx.Holds s.regs →
        IsaWitness.ModelIface.Model.__DecodeA64 (real := real) pc (enc2 x) s =
          (c.prog real x).run s := by
  intro c hc real _ x pc s ready hctx
  rcases List.mem_cons.1 hc with rfl | hc
  · have hb : featureAt s.regs .FEAT_BTI = false := by
      simpa [Atom.holds] using hctx _ (List.Mem.head _)
    rw [henc x]
    change IsaWitness.ModelIface.Model.__DecodeA64 (real := real) pc (enc1 (to1 x)) s =
      (IsaWitness.Std.BtiStep.decodePrefix f.seeIndex [] (D2 false x)).run s
    rw [hD false x]
    exact hdec false real (to1 x) pc s ready hb
  · rcases List.mem_cons.1 hc with rfl | hc
    · have hb : featureAt s.regs .FEAT_BTI = true := by
        simpa [Atom.holds] using hctx _ (List.Mem.head _)
      rw [henc x]
      change IsaWitness.ModelIface.Model.__DecodeA64 (real := real) pc (enc1 (to1 x)) s =
        (IsaWitness.Std.BtiStep.decodePrefix f.seeIndex [] (D2 true x)).run s
      rw [hD true x]
      exact hdec true real (to1 x) pc s ready hb
    · cases hc

private theorem pair_action_eq (rank : Int) (k1 : Forms.Impl.LdstKit.PairAction → Prog)
    (k2 : SimdFpData.LdstKit.PairAction → Prog)
    (hs : k1 .stop = k2 .stop) (hu : k1 .undefined = k2 .undefined)
    (ht : ∀ b, k1 (.transfer b) = k2 (.transfer b)) :
    k1 (Forms.Impl.LdstKit.pairAction rank) = k2 (SimdFpData.LdstKit.pairAction rank) := by
  unfold Forms.Impl.LdstKit.pairAction SimdFpData.LdstKit.pairAction
  split
  · exact hs
  · split
    · exact hu
    · exact ht true

private theorem pair_overlap_eq (ov : Bool) (k1 : Forms.Impl.LdstKit.PairAction → Prog)
    (k2 : SimdFpData.LdstKit.PairAction → Prog)
    (hs : k1 .stop = k2 .stop) (hu : k1 .undefined = k2 .undefined)
    (ht : ∀ b, k1 (.transfer b) = k2 (.transfer b)) :
    Forms.Impl.LdstKit.pairOverlap ov k1 = SimdFpData.LdstKit.pairOverlap ov k2 := by
  cases ov
  · exact ht false
  · unfold Forms.Impl.LdstKit.pairOverlap SimdFpData.LdstKit.pairOverlap
    simp only [↓reduceIte]
    congr 1; congr 1; funext r
    exact pair_action_eq r k1 k2 hs hu ht

private theorem eodW_eq (b : Bool) {p q : Prog} (h : p = q) :
    Forms.Impl.EodCases.eodW b p = IsaWitness.Std.EodCases.eodW b q := by
  subst h; cases b <;> rfl

private theorem bumps_eq (ks : List Nat) {p q : Prog} (h : p = q) :
    Forms.Impl.BtiStep.bumps ks p = IsaWitness.Std.BtiStep.bumps ks q := by
  subst h; induction ks with | nil => rfl | cons k ks ih => exact congrArg (Prog.bump k) ih

private theorem checkFpen_eq {p q : Prog} (h : p = q) :
    Forms.Impl.SimdAccess.checkFpen p = IsaWitness.Std.SimdAccess.checkFpen q := by
  subst h; rfl

private theorem accASIMD_eq (op : IsaWitness.ModelIface.Model.MemOp) (nt tc : Bool)
    {k1 k2 : IsaWitness.ModelIface.Model.AccessDescriptor → Prog} (h : ∀ a, k1 a = k2 a) :
    Forms.Impl.Mem.accASIMDProg op nt tc k1 = IsaWitness.Std.Mem.accASIMDProg op nt tc k2 := by
  have hk : k1 = k2 := funext h
  subst hk; rfl

private theorem baseProg_eq (rn : BitVec 5) {k1 k2 : BitVec 64 → Prog} (h : ∀ b, k1 b = k2 b) :
    Forms.Impl.LdstKit.baseProg rn k1 = IsaWitness.Std.LdstKit.baseProg rn k2 := by
  have hk : k1 = k2 := funext h
  subst hk; rfl

private theorem thenProg_eq (p q : Prog) :
    Forms.Impl.Prog.thenProg p q = IsaWitness.Std.Prog.thenProg p q := by
  induction p with
  | done => rfl
  | setRegs f fp k ih => exact congrArg (Prog.setRegs f fp) ih
  | bump site k ih => exact congrArg (Prog.bump site) ih
  | skip site k ih => exact congrArg (Prog.skip site) ih
  | peek f k ih => exact congrArg (Prog.peek f) (funext ih)
  | choose site u k ih => exact congrArg (Prog.choose site u) (funext ih)
  | test c t e iht ihe =>
    simp only [Forms.Impl.Prog.thenProg, IsaWitness.Std.Prog.thenProg, iht, ihe]
  | call c k ih => exact congrArg (Prog.call c) (funext ih)
  | raise e => rfl

private theorem writeVectorPair_eq (rt rt2 : Fin 32) {bits : Nat} (v w : BitVec bits)
    {p q : Prog} (h : p = q) :
    Forms.Impl.LdstKit.writeVectorPair rt rt2 v w p =
    IsaWitness.Std.LdstKit.writeVectorPair rt rt2 v w q := by
  subst h
  unfold Forms.Impl.LdstKit.writeVectorPair IsaWitness.Std.LdstKit.writeVectorPair
  rw [thenProg_eq, thenProg_eq]
  rfl

private theorem ldrPair_eq (m1 : Forms.Impl.LdstKit.VectorPairAddressing)
    (m2 : IsaWitness.Std.LdstKit.VectorPairAddressing)
    (s1 : Forms.Impl.LdstKit.VectorPairSize)
    (s2 : IsaWitness.Std.LdstKit.VectorPairSize)
    (hm : (m1 = .nonTemporal ∧ m2 = .nonTemporal) ∨ (m1 = .offset ∧ m2 = .offset) ∨
      (m1 = .preIndexed ∧ m2 = .preIndexed) ∨ (m1 = .postIndexed ∧ m2 = .postIndexed))
    (hs : (s1 = .single ∧ s2 = .single) ∨ (s1 = .double ∧ s2 = .double) ∨
      (s1 = .quad ∧ s2 = .quad))
    (rn : BitVec 5) (rt rt2 : Fin 32) (off : BitVec 64) (u : Bool) :
    Forms.Impl.LdstKit.ldrVectorPairProg m1 s1 rn rt rt2 off u =
    SimdFpData.LdstKit.ldrVectorPairProg m2 s2 rn rt rt2 off u := by
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · unfold Forms.Impl.LdstKit.ldrVectorPairProg SimdFpData.LdstKit.ldrVectorPairProg
    unfold Forms.Impl.LdstKit.pairPrefix IsaWitness.Std.LdstKit.pairPrefix
    apply checkFpen_eq; apply bumps_eq; apply accASIMD_eq; intro acc; apply baseProg_eq; intro base
    unfold Forms.Impl.LdstKit.readVectorPair IsaWitness.Std.LdstKit.readVectorPair
    apply congrArg (Prog.call _); funext left
    apply congrArg (Prog.call _); funext right
    unfold Forms.Impl.LdstKit.pairUnknown IsaWitness.Std.LdstKit.pairUnknown
    cases u
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact writeVectorPair_eq rt rt2 left right rfl
    · simp only [↓reduceIte]
      apply congrArg (Prog.choose 6 _); funext v
      apply congrArg (Prog.choose 6 _); funext w
      exact writeVectorPair_eq rt rt2 v w rfl

public theorem step_simdfp_ldnp : Forms.SimdFpPair.Ldnp.data.Step :=
  eod_step (D2 := Forms.SimdFpPair.Ldnp.program)
    (fun x : Forms.SimdFpPair.Ldnp.Fields =>
      (⟨x.opc, x.imm, x.rt2, x.rn, x.rt⟩ : SimdFpData.Forms.SimdFpPair.Ldnp.Fields))
    (fun _ => rfl)
    (fun b x => by
      rcases x with ⟨opc, imm, rt2, rn, rt⟩
      rcases bit2_cases opc with rfl | rfl | rfl | rfl
      · unfold Forms.SimdFpPair.Ldnp.program SimdFpData.Forms.SimdFpPair.Ldnp.program
          Forms.SimdFpPair.pairDecodeProg SimdFpData.Forms.SimdFpPair.pairDecodeProg
        exact pair_overlap_eq _ _ _ (eodW_eq b rfl) (eodW_eq b rfl)
          (fun u => eodW_eq b (ldrPair_eq _ _ _ _ (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
            _ _ _ _ u))
      · unfold Forms.SimdFpPair.Ldnp.program SimdFpData.Forms.SimdFpPair.Ldnp.program
          Forms.SimdFpPair.pairDecodeProg SimdFpData.Forms.SimdFpPair.pairDecodeProg
        exact pair_overlap_eq _ _ _ (eodW_eq b rfl) (eodW_eq b rfl)
          (fun u => eodW_eq b (ldrPair_eq _ _ _ _ (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl⟩))
            _ _ _ _ u))
      · unfold Forms.SimdFpPair.Ldnp.program SimdFpData.Forms.SimdFpPair.Ldnp.program
          Forms.SimdFpPair.pairDecodeProg SimdFpData.Forms.SimdFpPair.pairDecodeProg
        exact pair_overlap_eq _ _ _ (eodW_eq b rfl) (eodW_eq b rfl)
          (fun u => eodW_eq b (ldrPair_eq _ _ _ _ (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr ⟨rfl, rfl⟩))
            _ _ _ _ u))
      · rfl)
    SimdFpPairForms.Ldnp.decode_eq

public theorem step_simdfp_ldp_post : Forms.SimdFpPair.LdpPost.data.Step :=
  eod_step (D2 := Forms.SimdFpPair.LdpPost.program)
    (fun x : Forms.SimdFpPair.LdpPost.Fields =>
      (⟨x.opc, x.imm, x.rt2, x.rn, x.rt⟩ : SimdFpData.Forms.SimdFpPair.LdpPost.Fields))
    (fun _ => rfl)
    (fun b x => by
      rcases x with ⟨opc, imm, rt2, rn, rt⟩
      rcases bit2_cases opc with rfl | rfl | rfl | rfl
      · unfold Forms.SimdFpPair.LdpPost.program SimdFpData.Forms.SimdFpPair.LdpPost.program
          Forms.SimdFpPair.pairDecodeProg SimdFpData.Forms.SimdFpPair.pairDecodeProg
        exact pair_overlap_eq _ _ _ (eodW_eq b rfl) (eodW_eq b rfl)
          (fun u => eodW_eq b (ldrPair_eq _ _ _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
            (Or.inl ⟨rfl, rfl⟩) _ _ _ _ u))
      · unfold Forms.SimdFpPair.LdpPost.program SimdFpData.Forms.SimdFpPair.LdpPost.program
          Forms.SimdFpPair.pairDecodeProg SimdFpData.Forms.SimdFpPair.pairDecodeProg
        exact pair_overlap_eq _ _ _ (eodW_eq b rfl) (eodW_eq b rfl)
          (fun u => eodW_eq b (ldrPair_eq _ _ _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
            (Or.inr (Or.inl ⟨rfl, rfl⟩)) _ _ _ _ u))
      · unfold Forms.SimdFpPair.LdpPost.program SimdFpData.Forms.SimdFpPair.LdpPost.program
          Forms.SimdFpPair.pairDecodeProg SimdFpData.Forms.SimdFpPair.pairDecodeProg
        exact pair_overlap_eq _ _ _ (eodW_eq b rfl) (eodW_eq b rfl)
          (fun u => eodW_eq b (ldrPair_eq _ _ _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
            (Or.inr (Or.inr ⟨rfl, rfl⟩)) _ _ _ _ u))
      · rfl)
    SimdFpPairForms.LdpPost.decode_eq

public theorem step_simdfp_ldp_pre : Forms.SimdFpPair.LdpPre.data.Step :=
  eod_step (D2 := Forms.SimdFpPair.LdpPre.program)
    (fun x : Forms.SimdFpPair.LdpPre.Fields =>
      (⟨x.opc, x.imm, x.rt2, x.rn, x.rt⟩ : SimdFpData.Forms.SimdFpPair.LdpPre.Fields))
    (fun _ => rfl)
    (fun b x => by
      rcases x with ⟨opc, imm, rt2, rn, rt⟩
      rcases bit2_cases opc with rfl | rfl | rfl | rfl
      · unfold Forms.SimdFpPair.LdpPre.program SimdFpData.Forms.SimdFpPair.LdpPre.program
          Forms.SimdFpPair.pairDecodeProg SimdFpData.Forms.SimdFpPair.pairDecodeProg
        exact pair_overlap_eq _ _ _ (eodW_eq b rfl) (eodW_eq b rfl)
          (fun u => eodW_eq b (ldrPair_eq _ _ _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
            (Or.inl ⟨rfl, rfl⟩) _ _ _ _ u))
      · unfold Forms.SimdFpPair.LdpPre.program SimdFpData.Forms.SimdFpPair.LdpPre.program
          Forms.SimdFpPair.pairDecodeProg SimdFpData.Forms.SimdFpPair.pairDecodeProg
        exact pair_overlap_eq _ _ _ (eodW_eq b rfl) (eodW_eq b rfl)
          (fun u => eodW_eq b (ldrPair_eq _ _ _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
            (Or.inr (Or.inl ⟨rfl, rfl⟩)) _ _ _ _ u))
      · unfold Forms.SimdFpPair.LdpPre.program SimdFpData.Forms.SimdFpPair.LdpPre.program
          Forms.SimdFpPair.pairDecodeProg SimdFpData.Forms.SimdFpPair.pairDecodeProg
        exact pair_overlap_eq _ _ _ (eodW_eq b rfl) (eodW_eq b rfl)
          (fun u => eodW_eq b (ldrPair_eq _ _ _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
            (Or.inr (Or.inr ⟨rfl, rfl⟩)) _ _ _ _ u))
      · rfl)
    SimdFpPairForms.LdpPre.decode_eq

public theorem step_simdfp_ldp_offset : Forms.SimdFpPair.LdpOffset.data.Step :=
  eod_step (D2 := Forms.SimdFpPair.LdpOffset.program)
    (fun x : Forms.SimdFpPair.LdpOffset.Fields =>
      (⟨x.opc, x.imm, x.rt2, x.rn, x.rt⟩ : SimdFpData.Forms.SimdFpPair.LdpOffset.Fields))
    (fun _ => rfl)
    (fun b x => by
      rcases x with ⟨opc, imm, rt2, rn, rt⟩
      rcases bit2_cases opc with rfl | rfl | rfl | rfl
      · unfold Forms.SimdFpPair.LdpOffset.program SimdFpData.Forms.SimdFpPair.LdpOffset.program
          Forms.SimdFpPair.pairDecodeProg SimdFpData.Forms.SimdFpPair.pairDecodeProg
        exact pair_overlap_eq _ _ _ (eodW_eq b rfl) (eodW_eq b rfl)
          (fun u => eodW_eq b (ldrPair_eq _ _ _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))
            (Or.inl ⟨rfl, rfl⟩) _ _ _ _ u))
      · unfold Forms.SimdFpPair.LdpOffset.program SimdFpData.Forms.SimdFpPair.LdpOffset.program
          Forms.SimdFpPair.pairDecodeProg SimdFpData.Forms.SimdFpPair.pairDecodeProg
        exact pair_overlap_eq _ _ _ (eodW_eq b rfl) (eodW_eq b rfl)
          (fun u => eodW_eq b (ldrPair_eq _ _ _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))
            (Or.inr (Or.inl ⟨rfl, rfl⟩)) _ _ _ _ u))
      · unfold Forms.SimdFpPair.LdpOffset.program SimdFpData.Forms.SimdFpPair.LdpOffset.program
          Forms.SimdFpPair.pairDecodeProg SimdFpData.Forms.SimdFpPair.pairDecodeProg
        exact pair_overlap_eq _ _ _ (eodW_eq b rfl) (eodW_eq b rfl)
          (fun u => eodW_eq b (ldrPair_eq _ _ _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))
            (Or.inr (Or.inr ⟨rfl, rfl⟩)) _ _ _ _ u))
      · rfl)
    SimdFpPairForms.LdpOffset.decode_eq

end IsaWitness.Release.FormsStep.SimdFpPairLdp
