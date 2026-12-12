/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3SeeRetryArms
public import IsaWitness.Std.Cycle.Proof.S3SeeRaiserCensus
public import IsaWitness.Std.Cycle.Proof.S3CensusInventory
public import IsaWitness.Std.Cycle.Proof.S3CallNoSee
public import IsaWitness.Std.Base.Decode.SimdFallthrough

/-!
# SEE retry arms from decode-table certificates (decisions 234, 236, 241)

`RetryOutcome` is the conclusion of `PartSeeRetryV2` for one word `w` and post-raise state `s1`: arm (a), (b) or (c).
The lemmas here produce it from the readiness facts of the pre-decode state `sX`, the raise state
`s1 = bumpsState ks {sX with SEE := k}` (`S3SeeRaiseShape`), and a `decide`d certificate over the word's cube
(`S3SeeAboveCert`):
- `armA_cert`: the first form above `k` has SEE index `tgt`, which no SEE raiser has, so its programs are `NoSee`
  (the raiser census);
- `armB_simd`: no form above `k`, and the AdvSIMD decode falls through to its group's final clause
  (`SimdSegments.decodeFallthrough`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof.SeeRetryArms IsaWitness.Std.Cycle.Proof.SeeAboveCert

namespace IsaWitness.Std.Cycle.Proof.SeeRetryCert
set_option autoImplicit false

public section

/-- The conclusion of `PartSeeRetryV2` for the word `w` and the post-raise state `s1`. -/
@[expose] def RetryOutcome (real : Type) [SailReal real] (inv : InventoryWitnesses) (w : BitVec 32) (s1 : State) :
    Prop :=
  (∃ (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      classifyAbove inv (Register.SEE.get s1.regs) w = some d ∧
      cs ∈ d.witness.spec.cases ∧ cs.ctx.Holds s1.regs ∧
      UserReady d.form s1 ∧ Halted () s1 = .ok false s1 ∧
      CycleExecReady s1 ∧ Mem.Store.MemPremises s1 ∧
      (__DecodeA64 (real := real) (BitVec.toNat s1.regs._PC) w : SailM Unit) s1 =
        (cs.prog real d.fields).run s1 ∧
      (∀ e' t', (cs.prog real d.fields).run s1 = .error (.User e') t' → IsSEE e' = false)) ∨
    (classifyAbove inv (Register.SEE.get s1.regs) w = none ∧
      Halted () s1 = .ok false s1 ∧ CycleExecReady s1 ∧ Mem.Store.MemPremises s1 ∧
      (__DecodeA64 (real := real) (BitVec.toNat s1.regs._PC) w : SailM Unit) s1 =
        ((do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())) : SailM Unit) s1) ∨
    ((w = 0xD50321BF#32 ∨ w = 0xD50321FF#32) ∧
      classifyAbove inv (Register.SEE.get s1.regs) w = none ∧
      Halted () s1 = .ok false s1 ∧ CycleExecReady s1 ∧ Mem.Store.MemPremises s1 ∧
      (__DecodeA64 (real := real) (BitVec.toNat s1.regs._PC) w : SailM Unit) s1 =
        EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => EndOfInstruction ())
          (BtiStep.bumpsState [4018] { s1 with regs := Register.SEE.set 104 s1.regs }))

/-- The premises shared by every case: the readiness of the pre-decode state, the census gaps, the canonical inventory,
and the witnessed retry target of `w` above `k`. -/
structure RetryCtx (real : Type) [SailReal real] (inv : InventoryWitnesses) (sX : State) (k : Int)
    (w : BitVec 32) (f0 : Form) : Prop where
  ready : UserReady f0 sX
  exec : CycleExecReady sX
  mem : Mem.Store.MemPremises sX
  prim : PrimNoSee
  heavy : S3HeavySeeFree.HeavyFormsSeeFree
  slow : S3CensusSlow.CensusSlow
  canon : ∀ (f : Form) (W : FormWitness f), inv f = some W → fullInventory f = some W
  retry : ∀ f, classifyFormAbove k w = some f → (inv f).isSome

/-- A form outside the raiser census raises no `Error_See`, from any state. -/
theorem noSee_of_notRaiser (real : Type) [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {sX : State} {k : Int} {w : BitVec 32} {f0 : Form} (C : RetryCtx real inv sX k w f0) {g : Form}
    (hg : g ∉ S3SeeRaiserCensus.seeRaiserForms) (s1 : State) :
    ∀ W : FormWitness g, inv g = some W → ∀ cs ∈ W.spec.cases, ∀ x e t,
      (cs.prog real x).run s1 = .error (.User e) t → IsSEE e = false := by
  intro W hW cs hcs x e t h
  have hF := C.canon g W hW
  exact (S3SeeRaiserCensus.noSee_fullInventory C.heavy g W hF hg real cs hcs x).run C.prim
    (S3PartTakenCensus.drawsSafe_fullInventory C.slow g W hF real cs hcs x) h

/-- A form whose SEE index no raiser has is outside the raiser census. -/
theorem notRaiser_of_seeIndex {g : Form} {tgt : Int} (hi : g.seeIndex = tgt)
    (h : (S3SeeRaiserCensus.seeRaiserForms.all fun f => f.seeIndex != tgt) = true) :
    g ∉ S3SeeRaiserCensus.seeRaiserForms := by
  intro hm
  have := List.all_eq_true.1 h g hm
  simp [hi] at this

/-- **Arm (a) from a certificate.** -/
theorem armA_cert (real : Type) [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses} {sX : State}
    {k : Int} {w : BitVec 32} {f0 : Form} (C : RetryCtx real inv sX k w f0) (ks : List Nat) {M V : BitVec 32}
    (tgt : Int) (cube : w &&& M = V) (cert : certTarget k M V tgt = true)
    (notRaiser : (S3SeeRaiserCensus.seeRaiserForms.all fun f => f.seeIndex != tgt) = true) :
    RetryOutcome real inv w (BtiStep.bumpsState ks { sX with regs := Register.SEE.set k sX.regs }) := by
  obtain ⟨g, hg, hidx, hfl⟩ := classifyFormAbove_target_of_cert cube cert
  obtain ⟨hS, hHalt, hE, hM, hReady⟩ := retry_state k ks C.ready C.exec C.mem
  exact Or.inl (armA real hg hfl (C.retry g hg) hS hHalt hE hM hReady
    (fun W hW cs hcs x _ => noSee_of_notRaiser real C (notRaiser_of_seeIndex hidx notRaiser) _ W hW cs hcs x))

/-- **Arm (b) for an AdvSIMD raiser**: no form above `k`, and the decode falls through. -/
theorem armB_simd (real : Type) [SailReal real] {inv : InventoryWitnesses} {sX : State} {f0 : Form}
    (k : Int) (ks : List Nat) {w M V : BitVec 32}
    (hU : UserReady f0 sX) (hE : CycleExecReady sX) (hM : Mem.Store.MemPremises sX)
    (cube : w &&& M = V) (none : certNone k M V = true)
    (fall : Decode.SimdSegments.fallthroughCertified M V (some k) = true)
    (topM : M &&& Decode.SimdRouting.topMask = Decode.SimdRouting.topMask)
    (topV : V &&& Decode.SimdRouting.topMask = Decode.SimdRouting.topMask) :
    RetryOutcome real inv w (BtiStep.bumpsState ks { sX with regs := Register.SEE.set k sX.regs }) := by
  obtain ⟨hS, hHalt, hE1, hM1, -⟩ := retry_state k ks hU hE hM
  refine Or.inr (Or.inl (armB real (classifyFormAbove_none_of_cert cube none) hS hHalt hE1 hM1 ?_))
  exact Decode.SimdSegments.decodeFallthrough _ _ (some k) cube (Decode.SimdRouting.restrictTop cube topM topV)
    (fun n hn => by cases hn; exact Int.le_of_eq hS.symm) fall

end

end IsaWitness.Std.Cycle.Proof.SeeRetryCert
