/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.RetOffR

/-!
# `Release.TwoRun.RetWord`: the cycle decode step at the word `RET` (`0xd65f03c0`) (CT0 O9b)

`retWord_hdec`: the `hdec` premise of the instruction step at the card's `RET` word
(`RET X30`, `Rn = 30`), at the ALU label `aluLab P pubMem` (invariant `NoBti`), from the start
label `I ∧ R` to the `I` label, with the public set unchanged (RET writes only `_PC`, `BTYPE` and
locations outside a profiling-off public set). It is `ret_decodeExecute_spair_offSR` at
`retX = ⟨30⟩` (`retX_encode`). The card supplies `P` (`ltbPub`), `I`, `R` (`SEE = -1`) and the
single-run facts `hok` / `herr` / `hnoerr`. Not a CT0 claim.
-/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Std.UserView.SpeQuery (speReads)
set_option autoImplicit false

/-- The fields of `RET X30`. -/
@[expose] def retX : Impl.Forms.Branch.RET.data.Fields := { Rn := 30#5 }

/-- `RET X30` encodes as `0xd65f03c0`. -/
theorem retX_encode : Impl.Forms.Branch.RET.data.encode retX = 0xd65f03c0#32 := by decide

variable {er : Event → Event} {real : Type} [SailReal real]
variable [IsaWitness.ModelIface.Step.StepFacts] [IsaWitness.ModelIface.ModelFacts.ForArch]
variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]

/-- **O9b**: the cycle's decode step at `0xd65f03c0` (`RET X30`) at the ALU label, from `I ∧ R`
to `I`, public set unchanged. -/
theorem retWord_hdec {P : List Loc} {pubMem : Nat → Prop} {I R : State → Prop}
    (hI : ∀ s, I s → ProfOffInv s.regs)
    (hf : Loc.field .FeatureImpl ∈ P) (hpc : Loc.field ._PC ∈ P)
    (hvl : ∀ l ∈ P, isVlow l = false)
    (hR : ∀ l ∈ Impl.Forms.Branch.RET.data.reads, l ∈ P)
    (hspe : ∀ l ∈ speReads, l ∈ P) (hpm : Loc.bBitVec_64 .PMSIDR_EL1 ∈ P)
    (hamb : ∀ l ∈ P, ∀ w ∈ CycleAmbient, w.overlaps l = false)
    (hhalt : ∀ s, I s → haltedAt s.regs = false)
    (hready : ∀ s, I s → R s → UserReady Impl.Forms.Branch.RET.form s)
    (hok : ∀ (pc : Int) s t, UserReady Impl.Forms.Branch.RET.form s → I s →
      (__DecodeA64 (real := real) pc 0xd65f03c0#32 : SailM Unit) s = .ok () t → I t)
    (herr : ∀ (pc : Int) s e t, UserReady Impl.Forms.Branch.RET.form s → I s →
      (__DecodeA64 (real := real) pc 0xd65f03c0#32 : SailM Unit) s = .error e t → I t)
    (hnoerr : ∀ (pc : Int) s e t, I s → R s →
      (__DecodeA64 (real := real) pc 0xd65f03c0#32 : SailM Unit) s = .error e t → False) :
    SPairM er ⟨aluLab P pubMem, fun s => I s ∧ R s⟩ ⟨aluLab P pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab P pubMem, I⟩ Eq
      (__DecodeExecute (real := real) .__A64 0xd65f03c0#32)
      (__DecodeExecute (real := real) .__A64 0xd65f03c0#32) := by
  have h := ret_decodeExecute_spair_offSR (er := er) (real := real) (pubMem := pubMem)
    (R := R) (I' := NoBti) hI (fun s hs => profInv_noBti (hI s hs).1) hf hpc hvl hR hspe hpm
    hamb hhalt hready retX (by rw [retX_encode]; exact hok) (by rw [retX_encode]; exact herr)
    (by rw [retX_encode]; exact hnoerr)
  rw [retX_encode] at h
  exact h

end IsaWitness.Release.TwoRun
