/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.RetDecodeFlat
public import IsaWitness.Release.TwoRun.RetOffR
public import IsaWitness.Release.TwoRun.DecodeNoErr
public import IsaWitness.ModelIface.Step.Export.TwoRunHaltedOff

/-! # `Release.TwoRun.RetWordInv`: the `RET` word's decode pairing from one closure record (D2122 E-ret)

`retWord_spair`: the pairing of `__DecodeExecute` of an encoded `RET Xn` at the ALU label
`aluLab P pubMem`, from the start label `I ∧ R` to `I` (public set unchanged), given the closure
record `RetStepInv I` and `SEE = -1` under `R`. The rule is `ret_decodeExecute_spair_offSR`; its
single-run premises are discharged here: a normal return is a `RetFrame` step
(`ret_decode_run_flat`), so `I` holds after it by the record's `keep`; the decode cannot fail from
a `StepReady` state with `BTYPE` clear and no GCS (`ret_decode_ok_ready`); `UserReady` and
`haltedAt` come from the record's readiness facts. The public-set side conditions on `P` are the
rule's own. Not a CT0 claim.
-/

public section
namespace IsaWitness.Release.TwoRun.RetWord
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Std.UserView.SpeQuery (speReads)
set_option autoImplicit false

variable {I : State → Prop}

/-- `UserReady RET` at a record state with `SEE = -1`. -/
theorem RetStepInv.userReady (hI : RetStepInv I) {s : State} (h : I s)
    (hs : Register.SEE.get s.regs = -1) : UserReady Impl.Forms.Branch.RET.form s := by
  have u := (hI.ready s h).user
  exact ⟨u.el0, u.aarch64, u.aa64el0, hs ▸ (by decide), (fun k hk => nomatch hk),
    u.noAArch32Above, hI.impl s h, u.securityEncoding, hI.census s h⟩

theorem RetStepInv.halt [IsaWitness.ModelIface.Step.StepFacts] (hI : RetStepInv I) :
    ∀ s, I s → haltedAt s.regs = false :=
  fun s h => IsaWitness.ModelIface.Step.Export.TwoRunHaltedOff.haltedAt_false_of_debugOff
    (hI.ready s h).off

variable {er : Event → Event} {real : Type} [SailReal real] [SailReal.Laws real]
variable [IsaWitness.ModelIface.Step.StepFacts] [IsaWitness.ModelIface.ModelFacts.ForArch]
variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]

/-- **E-ret**: the decode pairing of `RET Xn` from the closure record and `SEE = -1`. -/
theorem retWord_spair {P : List Loc} {pubMem : Nat → Prop} {R : State → Prop}
    (x : Impl.Forms.Branch.RET.data.Fields) (hI : RetStepInv I)
    (hR : ∀ s, R s → Register.SEE.get s.regs = -1)
    (hf : Loc.field .FeatureImpl ∈ P) (hpc : Loc.field ._PC ∈ P)
    (hvl : ∀ l ∈ P, isVlow l = false)
    (hRd : ∀ l ∈ Impl.Forms.Branch.RET.data.reads, l ∈ P)
    (hspe : ∀ l ∈ speReads, l ∈ P) (hpm : Loc.bBitVec_64 .PMSIDR_EL1 ∈ P)
    (hamb : ∀ l ∈ P, ∀ w ∈ CycleAmbient, w.overlaps l = false) :
    SPairM er ⟨aluLab P pubMem, fun s => I s ∧ R s⟩ ⟨aluLab P pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab P pubMem, I⟩ Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.RET.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.RET.data.encode x)) :=
  have hbf : ∀ s, I s → ∀ s2 : State, s2.regs =
      Register.SEE.set Impl.Forms.Branch.RET.form.seeIndex s.regs → btiFault s2 = false :=
    fun s h => IsaWitness.Release.TwoRun.btiFault_of_btype (hI.prof s h).1.1
  IsaWitness.Release.TwoRun.ret_decodeExecute_spair_offSR (er := er) (real := real)
    (pubMem := pubMem) (R := R) (I' := NoBti) (fun s h => hI.prof s h)
    (fun s h => profInv_noBti (hI.prof s h).1) hf hpc hvl hRd hspe hpm hamb hI.halt
    (fun s h hr => hI.userReady h (hR s hr)) x
    (fun pc s t hu h hd => hI.keep s t h
      (ret_decode_run_flat x pc hu (hbf s h) (hI.ready s h) (hI.prof s h).1.2 hd))
    (fun pc s e t hu h he => by
      obtain ⟨t', ht⟩ := IsaWitness.Release.TwoRun.ret_decode_ok_ready x pc hu (hbf s h)
        (hI.ready s h) (hI.prof s h).1.2
      rw [ht] at he; cases he)
    (fun pc s e t h hr he => by
      obtain ⟨t', ht⟩ := IsaWitness.Release.TwoRun.ret_decode_ok_ready x pc
        (hI.userReady h (hR s hr)) (hbf s h) (hI.ready s h) (hI.prof s h).1.2
      rw [ht] at he; cases he)

end IsaWitness.Release.TwoRun.RetWord
