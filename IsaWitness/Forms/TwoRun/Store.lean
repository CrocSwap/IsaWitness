/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.LoadG

/-!
# `Forms.TwoRun.Store`: two-run rule for the unsigned-offset GPR stores (D1634)

`pair_storeU`: from `L` to `L'` for `storeUProg` (STR, STRB, STRH, unsigned offset). The stored
value is read from `Rt` and may be secret: it is passed to the write unconstrained. The address is
public (the base register and the system access controls are public). The memory write enters
through the named OPEN premise `MemWritePair er L L'`, whose output label `L'` the caller chooses
(typically `pubMem` minus the written bytes). The store writes no GPR, so `L'` keeps `L.pub`
(through the premise's output label) and the SPE sampling tail runs at `L'`.

`storeU_decode_pairG`: the decoder rule for any `storeUProg` form under `GcsInv`.
-/

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
open IsaWitness.ModelIface LdstKit Regime BtiStep Mem Forms.AddSubShift
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
set_option autoImplicit false

variable [A : Facts] {er : Event → Event}

/-- The aligned-GPR store rule. -/
theorem pair_storeU {L L' : Lab} (dsz : Nat) (Rn Rt : BitVec 5) (offset : BitVec 64)
    (hsys : ∀ l ∈ sysReads, l ∈ L.pub) (hsys' : ∀ l ∈ sysReads, l ∈ L'.pub)
    (hRn : ∀ s s' : State, Low L s s' → rd64 Rn s.regs = rd64 Rn s'.regs)
    (hinvS : ∀ r, L'.inv r → L'.inv (speGPR r))
    (hwrite : MemWritePair er L L')
    (hexc : PairM er L L L Eq (Call.exc Exc.spAlignmentFault).run
      (Call.exc Exc.spAlignmentFault).run)
    (hundef : UndefPair er L) :
    ProgPair er L L L' (storeUProg dsz Rn Rt offset) (storeUProg dsz Rn Rt offset) := by
  have hS : ∀ {s s' : State}, Low L s s' → SysEq s.regs s'.regs :=
    fun h => sysEq_of_sys (fun l hl => h.regs l (hsys l hl))
  have tail : ∀ base : BitVec 64, ∀ acc : Model.AccessDescriptor,
      ProgPair er L L L' (.peek (storeData dsz Rt) fun d =>
          .call (fun _ => Call.mem (Mem.Call.write (base + offset) (dbytes dsz) acc
            (Model.BitVec.castWidth d))) fun _ => speTail)
        (.peek (storeData dsz Rt) fun d =>
          .call (fun _ => Call.mem (Mem.Call.write (base + offset) (dbytes dsz) acc
            (Model.BitVec.castWidth d))) fun _ => speTail) := by
    intro base acc
    refine pair_peek (V := fun _ _ => True) (fun _ _ _ => trivial) (fun d d' _ => ?_)
    exact pair_call (M := L') (V := fun _ _ => True)
      (fun s s' h => hwrite _ _ _ _ _ s s' h) (fun _ _ _ => pair_speTail hsys' hinvS)
  unfold storeUProg accGPRProg
  refine pair_bump (pair_bump (pair_choose (fun l s s' h => hundef _ l s s' h) fun D =>
    pair_skip (fun s s' h => accSites_agree (hS h))
      (pair_peek (V := Eq) (fun s s' h => accGPR0_agree (hS h) _ _ _ D) fun acc _ e => ?_)))
  subst e
  unfold baseProg
  split
  · unfold spCheckProg
    have hp : ProgPair er L L L' (.peek (fun r => r.SP_EL0) fun base =>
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

/-- The decoder rule for an unsigned-offset store form under `GcsInv`; the output memory policy
`pubMem'` is the one `MemWritePair` delivers. -/
theorem storeU_decode_pairG {f : Form} (d : FormData f) (hl : d.lawful = false)
    (hstep : d.Step) (E : BtiStep.ExecSpec d.Fields) (see : Int) (ks : List Nat)
    (hc : d.cases = BtiStep.cases E see ks) (Rn Rt : d.Fields → BitVec 5)
    (hE : ∀ x, ∃ a o, E.prog x = storeUProg a (Rn x) (Rt x) o)
    {pub : List Loc} {pubMem pubMem' : Nat → Prop} (hf : Loc.field .FeatureImpl ∈ pub)
    (hsys : ∀ l ∈ sysReads, l ∈ pub)
    (hwrite : MemWritePair er (gcsLab pub pubMem) (gcsLab pub pubMem'))
    (hexc : PairM er (gcsLab pub pubMem) (gcsLab pub pubMem) (gcsLab pub pubMem) Eq
      (Call.exc Exc.spAlignmentFault).run (Call.exc Exc.spAlignmentFault).run)
    (hundef : UndefPair er (gcsLab pub pubMem))
    (real : Type) [SailReal real] (x : d.Fields)
    (hRn : ∀ hn : (Rn x).toNat < 31, Loc.gpr ⟨(Rn x).toNat, hn⟩ ∈ pub)
    (pc : Int) {s s' : State} (hu : UserReady f s) (hu' : UserReady f s')
    (hs : Low (gcsLab pub pubMem) s s') :
    PairAt er (gcsLab pub pubMem) (gcsLab pub pubMem') (fun _ _ => True)
      (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (d.encode x)) s s' := by
  refine decode_pair d hl hstep (fun s hu => hc ▸ BtiStep.covers f E see ks s hu)
    (hc ▸ btiCases_ctx E see ks hf) real x ?_ pc hu hu' hs
  rw [hc]
  intro c hcm
  refine pair_btiCases (er := er) (L := gcsLab pub pubMem) (Le := gcsLab pub pubMem)
    (L' := gcsLab pub pubMem') E see ks
    (fun l hl => (see_or_misses l).imp id (fun h => ⟨hl, h⟩))
    (fun _ h => gcsInv_frames (BtiStep.see_frames see) (by decide) (by decide) h)
    (fun _ h => brInv_noBti h.1) x ?_ c hcm real
  obtain ⟨a, o, e⟩ := hE x
  rw [e]
  exact pair_storeU a (Rn x) (Rt x) o hsys hsys (rd64_low hRn)
    (fun _ h => gcsInv_frames spe_frames (by decide) (by decide) h) hwrite hexc hundef

end IsaWitness.Forms.TwoRun
