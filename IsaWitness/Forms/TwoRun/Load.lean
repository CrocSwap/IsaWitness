/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.PublicForm
public import IsaWitness.Forms.LoadStore.Data6
public import IsaWitness.Forms.TwoRun.AddSubImm

/-!
# `Forms.TwoRun.Load`: two-run rule for aligned GPR loads (D1634)

`LDR{,B,H,SB,SH,SW} Rt, [Rn, #imm]` (`LdstKit.loadUProg`, unsigned offset) from low states whose
system access controls (`sysReads`) and base register are public: both runs compute the same
access descriptor and address, fault identically, and the loaded value, possibly secret, lands in
`Rt`, which leaves the label (`pair_loadU`). The memory read itself enters as the named premise
`MemReadPair`; the stack-alignment exception (`Rn = SP`) and value draws as `CallsPair` /
`UndefPair`.
-/

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.ModelIface LdstKit Regime BtiStep Mem Forms.AddSubShift
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
set_option autoImplicit false

/-- `SysEq` from agreement on the system access controls alone. -/
theorem sysEq_of_sys {r r' : Model.Regs} (h : Agree sysReads r r') : SysEq r r' where
  feat := by
    have := congrArg (fun q : Model.Regs => q.FeatureImpl)
      (h _ (by decide : Loc.field .FeatureImpl ∈ sysReads))
    simpa [Loc.copy] using this
  sp := agree_SP_EL0 h (by decide)
  tstate := by
    have := congrArg (fun q : Model.Regs => q.TSTATE) (h _ (by
        decide : Loc.field .TSTATE ∈ sysReads))
    simpa [Loc.copy] using this
  inflight := agree_bBool h .SPESampleInFlight (by decide)
  subclass := by
    have := congrArg (fun q : Model.Regs => q.bank_BitVec_8 .SPESampleSubclass)
      (h _ (by decide : Loc.bBitVec_8 .SPESampleSubclass ∈ sysReads))
    simpa [Loc.copy] using this
  b64 := fun k hk => agree_b64 h k (List.mem_append_right _ (List.mem_map.2 ⟨k, hk, rfl⟩))

/-- A GPR write never overlaps a non-GPR location. -/
theorem xFp_misses {Rt : BitVec 5} {l : Loc} (hl : ∀ i, l ≠ Loc.gpr i) :
    ∀ w ∈ xFp Rt, w.overlaps l = false := by
  intro w hw
  unfold xFp at hw
  split at hw
  · simp only [List.mem_singleton] at hw
    subst hw
    cases h : (Loc.gpr _).overlaps l
    · rfl
    · rcases overlaps_eq h with e | ⟨_, e, _⟩ | ⟨_, e, _⟩
      · exact absurd e.symm (hl _)
      · cases e
      · cases e
  · simp at hw

/-- `speGPR` writes values determined by the public `SPESampleSubclass`. -/
theorem speGPR_agree {r r' : Model.Regs}
    (h : r.bank_BitVec_8 .SPESampleSubclass = r'.bank_BitVec_8 .SPESampleSubclass) :
    Agree speFp (speGPR r) (speGPR r') := by
  intro l hl
  simp only [speFp, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl <;>
    simp [speGPR, Loc.copy, h]

variable [A : Facts] {er : Event → Event}

/-- The SPE sampling tail keeps any label in which the system access controls are public. -/
theorem pair_speTail {M Le : Lab} (hsys : ∀ l ∈ sysReads, l ∈ M.pub)
    (hinv : ∀ r, M.inv r → M.inv (speGPR r)) :
    ProgPair er M Le M speTail speTail := by
  have hS : ∀ {s s' : State}, Low M s s' → SysEq s.regs s'.regs :=
    fun h => sysEq_of_sys (fun l hl => h.regs l (hsys l hl))
  unfold speTail
  refine pair_test (fun s s' h => (hS h).inflight) (pair_setRegs ?_ (pair_done (Lab.Le.refl _)))
    (pair_done (Lab.Le.refl _))
  refine low_setRegs_pub (fun _ => spe_frames) (fun _ => spe_frames)
    (fun s s' h => speGPR_agree (hS h).subclass) (fun l hl => ?_) (fun _ h => h)
    (fun s h => hinv _ h) (fun s h => hinv _ h)
  by_cases ho : ∃ w ∈ speFp, w.overlaps l = true
  · obtain ⟨w, hw, hov⟩ := ho
    left
    rcases overlaps_eq hov with e | ⟨_, e, _⟩ | ⟨_, e, _⟩
    · exact e ▸ hw
    · subst e; simp [speFp] at hw
    · subst e; simp [speFp] at hw
  · right
    refine ⟨hl, fun w hw => ?_⟩
    cases h : w.overlaps l
    · rfl
    · exact absurd ⟨w, hw, h⟩ ho

/-- The aligned-GPR load rule. -/
theorem pair_loadU {L : Lab} (dsz regsize : Nat) (signed : Bool) (Rn Rt : BitVec 5)
    (offset : BitVec 64)
    (hsys : ∀ l ∈ sysReads, l ∈ L.pub)
    (hRn : ∀ s s' : State, Low L s s' → rd64 Rn s.regs = rd64 Rn s'.regs)
    (hinvX : ∀ v r, L.inv r → L.inv (writeX64 Rt v r))
    (hinvS : ∀ r, L.inv r → L.inv (speGPR r))
    (hread : MemReadPair er L)
    (hexc : PairM er L L L Eq (Call.exc Exc.spAlignmentFault).run
      (Call.exc Exc.spAlignmentFault).run)
    (hundef : UndefPair er L) :
    ProgPair er L L (L.drop (xFp Rt)) (loadUProg dsz regsize signed Rn Rt offset)
      (loadUProg dsz regsize signed Rn Rt offset) := by
  have hS : ∀ {s s' : State}, Low L s s' → SysEq s.regs s'.regs :=
    fun h => sysEq_of_sys (fun l hl => h.regs l (hsys l hl))
  have hsysM : ∀ l ∈ sysReads, l ∈ (L.drop (xFp Rt)).pub := by
    intro l hl
    simp only [Lab.drop, List.mem_filter, List.all_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true]
    refine ⟨hsys l hl, xFp_misses ?_⟩
    intro i e
    subst e
    simp [sysReads, sys64] at hl
  have tail : ∀ base : BitVec 64, ∀ acc : Model.AccessDescriptor,
      ProgPair er L L (L.drop (xFp Rt))
        (.call (fun _ => Call.mem (Mem.Call.read (base + offset) (dbytes dsz) acc))
          fun d => setX Rt (loadVal dsz regsize signed (Model.BitVec.castWidth d)) speTail)
        (.call (fun _ => Call.mem (Mem.Call.read (base + offset) (dbytes dsz) acc))
          fun d => setX Rt (loadVal dsz regsize signed (Model.BitVec.castWidth d)) speTail) := by
    intro base acc
    refine pair_call (M := L) (V := fun _ _ => True) (fun s s' h => hread _ _ _ s s' h)
      (fun d d' _ => ?_)
    unfold setX
    refine pair_setRegs (low_setRegs (fun _ => x_frames _ _) (fun _ => x_frames _ _)
      (fun l hl => mem_drop hl) (fun _ h => h) (fun s h => hinvX _ _ h)
      (fun s h => hinvX _ _ h)) ?_
    exact pair_speTail hsysM hinvS
  unfold loadUProg accGPRProg
  refine pair_bump (pair_bump (pair_choose (fun l s s' h => hundef _ l s s' h) fun D =>
    pair_skip (fun s s' h => accSites_agree (hS h))
      (pair_peek (V := Eq) (fun s s' h => accGPR0_agree (hS h) _ _ _ D) fun acc _ e => ?_)))
  subst e
  unfold baseProg
  split
  · unfold spCheckProg
    have hp : ProgPair er L L (L.drop (xFp Rt)) (.peek (fun r => r.SP_EL0) fun base =>
        .call (fun _ => Call.mem (Mem.Call.read (base + offset) (dbytes dsz) acc))
          fun d => setX Rt (loadVal dsz regsize signed (Model.BitVec.castWidth d)) speTail)
        (.peek (fun r => r.SP_EL0) fun base =>
        .call (fun _ => Call.mem (Mem.Call.read (base + offset) (dbytes dsz) acc))
          fun d => setX Rt (loadVal dsz regsize signed (Model.BitVec.castWidth d)) speTail) :=
      pair_peek (V := Eq) (fun s s' h => (hS h).sp) fun base _ e => e ▸ tail base acc
    exact pair_bump (pair_skip (fun s s' h => by rw [regime0Sites_agree (hS h)])
      (pair_test (fun s s' h => spBad_agree (hS h))
        (pair_call (V := Eq) (fun s s' h => hexc s s' h) fun _ _ _ => hp) hp))
  · exact pair_peek (V := Eq) (fun s s' h => hRn s s' h) fun base _ e => e ▸ tail base acc

omit A in
/-- The base register value agrees when the base GPR is public (`Rn = 31` reads no GPR). -/
theorem rd64_low {L : Lab} {Rn : BitVec 5}
    (h : ∀ hn : Rn.toNat < 31, Loc.gpr ⟨Rn.toNat, hn⟩ ∈ L.pub) :
    ∀ s s' : State, Low L s s' → rd64 Rn s.regs = rd64 Rn s'.regs := by
  intro s s' hs
  unfold rd64
  split
  · rfl
  · rename_i hn
    have hn' : Rn.toNat < 31 := by have := Rn.isLt; omega
    have e := agree_gpr hs.regs ⟨_, hn'⟩ (h hn')
    simp only [Vector.getElem?_eq_getElem hn']
    exact congrArg (fun v => (some v).getD 0) e

/-- The decoder rule for an unsigned-offset load form (any form whose program is `loadUProg`). -/
theorem loadU_decode_pair {f : Form} (d : FormData f) (hl : d.lawful = false) (hstep : d.Step)
    (E : BtiStep.ExecSpec d.Fields) (see : Int) (ks : List Nat)
    (hc : d.cases = BtiStep.cases E see ks) (Rn Rt : d.Fields → BitVec 5)
    (hE : ∀ x, ∃ a b c o, E.prog x = loadUProg a b c (Rn x) (Rt x) o)
    {pub : List Loc} {pubMem : Nat → Prop} (hf : Loc.field .FeatureImpl ∈ pub)
    (hsys : ∀ l ∈ sysReads, l ∈ pub)
    (hread : MemReadPair er (aluLab pub pubMem))
    (hexc : PairM er (aluLab pub pubMem) (aluLab pub pubMem) (aluLab pub pubMem) Eq
      (Call.exc Exc.spAlignmentFault).run (Call.exc Exc.spAlignmentFault).run)
    (hundef : UndefPair er (aluLab pub pubMem))
    (real : Type) [SailReal real] (x : d.Fields)
    (hRn : ∀ hn : (Rn x).toNat < 31, Loc.gpr ⟨(Rn x).toNat, hn⟩ ∈ pub)
    (pc : Int) {s s' : State} (hu : UserReady f s) (hu' : UserReady f s')
    (hs : Low (aluLab pub pubMem) s s') :
    PairAt er (aluLab pub pubMem) ((aluLab pub pubMem).drop (xFp (Rt x))) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (d.encode x)) s s' := by
  have hxb : ∀ w ∈ xFp (Rt x), ∀ l ∈ BtiStep.btiReads, w.overlaps l = false :=
    fun w hw l hl => xFp_misses (by intro i e; subst e; simp [BtiStep.btiReads] at hl) w hw
  have hsb : ∀ w ∈ speFp, ∀ l ∈ BtiStep.btiReads, w.overlaps l = false := by decide
  refine decode_pair d hl hstep (fun s hu => hc ▸ BtiStep.covers f E see ks s hu)
    (hc ▸ btiCases_ctx E see ks hf) real x ?_ pc hu hu' hs
  rw [hc]
  intro c hcm
  refine pair_btiCases (er := er) (L := aluLab pub pubMem) (Le := aluLab pub pubMem)
    (L' := (aluLab pub pubMem).drop (xFp (Rt x))) E see ks
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => noBti_frames (BtiStep.see_frames see) see_misses_bti h) (fun _ h => h) x ?_
    c hcm real
  obtain ⟨a, b, c, o, e⟩ := hE x
  rw [e]
  exact pair_loadU a b c (Rn x) (Rt x) o hsys (rd64_low hRn)
    (fun v _ h => noBti_frames (x_frames _ v) hxb h) (fun _ h => noBti_frames spe_frames hsb h)
    hread hexc hundef

omit A in
/-- The program counter stays public across a GPR load. -/
theorem pc_pub_xFp {pub : List Loc} {pubMem : Nat → Prop} (hpc : Loc.field ._PC ∈ pub)
    (Rt : BitVec 5) : Loc.field ._PC ∈ ((aluLab pub pubMem).drop (xFp Rt)).pub := by
  simp only [Lab.drop, aluLab, List.mem_filter, List.all_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true]
  exact ⟨hpc, xFp_misses (fun i e => by cases e)⟩

end IsaWitness.Forms.TwoRun
