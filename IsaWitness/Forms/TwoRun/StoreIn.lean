/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.Store

/-!
# `Forms.TwoRun.StoreIn`: store premises that keep unrelated memory public (D1634, D1678)

`MemWritePair er L L'` has one output label for every address, so `L'.pubMem` has to drop every
byte any store could write (reviewer-2, stores MED-1). The output label of a single-step contract
is static, while a store's physical address depends on the base register's runtime value. The
premises here instead name a static region:
* `MemWritePairIn er L W` (OPEN): a write of possibly different values ends low at `L` with only
  the caller's region `W` dropped from `pubMem`. DEGENERATE as stated: like `MemWritePair` it
  quantifies over every virtual address, so it holds only if `W` covers all memory an EL0 write can
  reach. The targeted form (only the store's own translated range must lie in `W`) comes with the
  port of the stores to the state-invariant layer (`TablesPublic`).
* `MemWritePairEq er L` (OPEN): a write of the SAME value in both runs ends low at `L`, with
  `pubMem` unchanged. With `Rt` public (`pair_storeU_pubVal`), spilling a public register keeps
  memory public.
Both are model obligations of the translation/permission class of the loads (`TablesPublic`,
`translationControlLocs` public): their discharge needs the state-invariant layer (`SLab`), as
for `SLoad`.
-/

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.ModelIface LdstKit Regime BtiStep Mem Forms.AddSubShift
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
set_option autoImplicit false

/-- `L` with the bytes of `W` made secret. -/
@[expose] def labDropMem (L : Lab) (W : Nat → Prop) : Lab :=
  { L with pubMem := fun pa => L.pubMem pa ∧ ¬ W pa }

/-- OPEN premise: a write of possibly different values leaves only the region `W` secret. -/
@[expose] def MemWritePairIn (er : Event → Event) (L : Lab) (W : Nat → Prop) : Prop :=
  MemWritePair er L (labDropMem L W)

/-- OPEN premise: a write of the same value in both runs keeps `L`. -/
@[expose] def MemWritePairEq (er : Event → Event) (L : Lab) : Prop :=
  ∀ (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (v : BitVec (n * 8)),
    PairM er L L L (fun _ _ => True) (Call.mem (Mem.Call.write va n acc v)).run
      (Call.mem (Mem.Call.write va n acc v)).run

/-- The stored data is a function of `rd64 Rt`. -/
theorem storeData_eq {dsz : Nat} {Rt : BitVec 5} {r r' : Regs} (h : rd64 Rt r = rd64 Rt r') :
    storeData dsz Rt r = storeData dsz Rt r' := by
  unfold rd64 at h
  unfold storeData
  by_cases hz : Rt.toNat = 31 <;> simp_all

variable [A : Facts] {er : Event → Event}

/-- The aligned-GPR store rule for a public data register: memory policy unchanged. -/
theorem pair_storeU_pubVal {L : Lab} (dsz : Nat) (Rn Rt : BitVec 5) (offset : BitVec 64)
    (hsys : ∀ l ∈ sysReads, l ∈ L.pub)
    (hRn : ∀ s s' : State, Low L s s' → rd64 Rn s.regs = rd64 Rn s'.regs)
    (hRt : ∀ s s' : State, Low L s s' → rd64 Rt s.regs = rd64 Rt s'.regs)
    (hinvS : ∀ r, L.inv r → L.inv (speGPR r))
    (hwrite : MemWritePairEq er L)
    (hexc : PairM er L L L Eq (Call.exc Exc.spAlignmentFault).run
      (Call.exc Exc.spAlignmentFault).run)
    (hundef : UndefPair er L) :
    ProgPair er L L L (storeUProg dsz Rn Rt offset) (storeUProg dsz Rn Rt offset) := by
  have hS : ∀ {s s' : State}, Low L s s' → SysEq s.regs s'.regs :=
    fun h => sysEq_of_sys (fun l hl => h.regs l (hsys l hl))
  have tail : ∀ base : BitVec 64, ∀ acc : Model.AccessDescriptor,
      ProgPair er L L L (.peek (storeData dsz Rt) fun d =>
          .call (fun _ => Call.mem (Mem.Call.write (base + offset) (dbytes dsz) acc
            (Model.BitVec.castWidth d))) fun _ => speTail)
        (.peek (storeData dsz Rt) fun d =>
          .call (fun _ => Call.mem (Mem.Call.write (base + offset) (dbytes dsz) acc
            (Model.BitVec.castWidth d))) fun _ => speTail) := by
    intro base acc
    refine pair_peek (V := Eq) (fun s s' h => storeData_eq (hRt s s' h)) (fun d d' e => ?_)
    subst e
    exact pair_call (M := L) (V := fun _ _ => True)
      (fun s s' h => hwrite _ _ _ _ s s' h) (fun _ _ _ => pair_speTail hsys hinvS)
  unfold storeUProg accGPRProg
  refine pair_bump (pair_bump (pair_choose (fun l s s' h => hundef _ l s s' h) fun D =>
    pair_skip (fun s s' h => accSites_agree (hS h))
      (pair_peek (V := Eq) (fun s s' h => accGPR0_agree (hS h) _ _ _ D) fun acc _ e => ?_)))
  subst e
  unfold baseProg
  split
  · unfold spCheckProg
    have hp : ProgPair er L L L (.peek (fun r => r.SP_EL0) fun base =>
        .peek (storeData dsz Rt) fun d =>
          .call (fun _ => Call.mem (Mem.Call.write (base + offset) (dbytes dsz) acc
            (Model.BitVec.castWidth d))) fun _ => speTail)
        (.peek (fun r => r.SP_EL0) fun base =>
        .peek (storeData dsz Rt) fun d =>
          .call (fun _ => Call.mem (Mem.Call.write (base + offset) (dbytes dsz) acc
            (Model.BitVec.castWidth d))) fun _ => speTail) :=
      pair_peek (V := Eq) (fun s s' h => (hS h).sp) fun base _ e => e ▸ tail base acc
    exact pair_bump (pair_skip (fun s s' h => by rw [regime0Sites_agree (hS h)])
      (pair_test (fun s s' h => spBad_agree (hS h))
        (pair_call (V := Eq) (fun s s' h => hexc s s' h) fun _ _ _ => hp) hp))
  · exact pair_peek (V := Eq) (fun s s' h => hRn s s' h) fun base _ e => e ▸ tail base acc

/-- The decoder rule for a store of a public register under `GcsInv`: memory policy unchanged. -/
theorem storeU_decode_pairG_pubVal {f : Form} (d : FormData f) (hl : d.lawful = false)
    (hstep : d.Step) (E : BtiStep.ExecSpec d.Fields) (see : Int) (ks : List Nat)
    (hc : d.cases = BtiStep.cases E see ks) (Rn Rt : d.Fields → BitVec 5)
    (hE : ∀ x, ∃ a o, E.prog x = storeUProg a (Rn x) (Rt x) o)
    {pub : List Loc} {pubMem : Nat → Prop} (hf : Loc.field .FeatureImpl ∈ pub)
    (hsys : ∀ l ∈ sysReads, l ∈ pub)
    (hwrite : MemWritePairEq er (gcsLab pub pubMem))
    (hexc : PairM er (gcsLab pub pubMem) (gcsLab pub pubMem) (gcsLab pub pubMem) Eq
      (Call.exc Exc.spAlignmentFault).run (Call.exc Exc.spAlignmentFault).run)
    (hundef : UndefPair er (gcsLab pub pubMem))
    (real : Type) [SailReal real] (x : d.Fields)
    (hRn : ∀ hn : (Rn x).toNat < 31, Loc.gpr ⟨(Rn x).toNat, hn⟩ ∈ pub)
    (hRt : ∀ hn : (Rt x).toNat < 31, Loc.gpr ⟨(Rt x).toNat, hn⟩ ∈ pub)
    (pc : Int) {s s' : State} (hu : UserReady f s) (hu' : UserReady f s')
    (hs : Low (gcsLab pub pubMem) s s') :
    PairAt er (gcsLab pub pubMem) (gcsLab pub pubMem) (fun _ _ => True)
      (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (d.encode x)) s s' := by
  refine decode_pair d hl hstep (fun s hu => hc ▸ BtiStep.covers f E see ks s hu)
    (hc ▸ btiCases_ctx E see ks hf) real x ?_ pc hu hu' hs
  rw [hc]
  intro c hcm
  refine pair_btiCases (er := er) (L := gcsLab pub pubMem) (Le := gcsLab pub pubMem)
    (L' := gcsLab pub pubMem) E see ks
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => gcsInv_frames (BtiStep.see_frames see) (by decide) (by decide) h)
    (fun _ h => brInv_noBti h.1) x ?_ c hcm real
  obtain ⟨a, o, e⟩ := hE x
  rw [e]
  exact pair_storeU_pubVal a (Rn x) (Rt x) o hsys (rd64_low hRn) (rd64_low hRt)
    (fun _ h => gcsInv_frames spe_frames (by decide) (by decide) h) hwrite hexc hundef

end IsaWitness.Forms.TwoRun
