/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6CheckedTable
public import IsaWitness.Release.Export.L6CheckedCrypto

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.L6.L2

namespace IsaWitness.Release.Export.L6Access
set_option autoImplicit false
open IsaWitness.Forms IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Cycle.Proof.L6.L5B

open IsaWitness.Forms.Impl.Forms.VectorArithmetic
open IsaWitness.Forms.Impl.Forms
open IsaWitness.Release.L6.L5A
theorem satStore_returns {w : Nat} (dst : Fin 32) (result : BitVec w × Bool) :
    L2.Prog.Returns (SaturatingResult.store dst result) := by
  unfold SaturatingResult.store
  split
  · intro s
    rw [Prog.run_setRegs]
    exact writeV_returns dst (fun _ => result.1) _
  · exact writeV_returns _ _

namespace AccessExit
variable {W : Footprint} {x : State}

section
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts] [RestoreAlg.Facts]



theorem satProg (tr : TrapProjection) {w : Nat} (sites : List Nat) (dst : Fin 32) (value : Regs →
  BitVec w × Bool) :
    AccessExit W x (SaturatingResult.prog sites dst value) := by
  unfold SaturatingResult.prog
  apply AccessExit.checkAdvSimd tr
  apply AccessExit.of_fpStop
  exact FpStop.control.bumps sites (FpStop.peek fun r => FpStop.of_returns (satStore_returns dst r))

theorem satGuarded (tr : TrapProjection) {F : Type} {G : F → Type} {n : F → Nat} (geometry : (a : F)
  → Option (G a))
    (dst : F → Fin 32) (sites : (a : F) → G a → List Nat)
    (value : (a : F) → G a → Regs → BitVec (n a) × Bool)
    (h : ∀ a g, Impl.SimdAccess.ReadsRegs Impl.VectorResult.reads (value a g)) (a : F) :
    AccessExit W x ((SaturatingResult.guardedExec geometry dst sites value h).prog a) := by
  show AccessExit W x (match geometry a with
    | none => .raise (fun _ => .Error_Undefined ())
    | some g => SaturatingResult.prog (sites a g) (dst a) (value a g))
  split
  · exact AccessExit.undefined
  · exact satProg tr _ _ _

omit [RestoreAlg.Facts] in
theorem featureWrap {F : Type} (f : Feature) (E : Impl.BtiStep.ExecSpec F) (hE : ∀ a, AccessExit W x
  (E.prog a))
    (a : F) : AccessExit W x ((Impl.FeatureProgram.wrap f E).prog a) :=
  AccessExit.closed.test (hE a) AccessExit.undefined

end

theorem ite {c : Prop} [Decidable c] {p q : Prog} (hp : AccessExit W x p) (hq : AccessExit W x q) :
    AccessExit W x (if c then p else q) := by
  split
  · exact hp
  · exact hq

/-- A `SEE` raise leaves the state alone and is not a taken exception. -/
theorem raiseSee (msg : String) : AccessExit W x (.raise fun _ => .Error_See msg) := by
  intro G _ t _ _ u
  refine ⟨fun e he _ _ => ?_, fun he => ?_⟩
  · rw [Prog.run_raise] at he; cases he; rfl
  · rw [Prog.run_raise] at he; cases he

end AccessExit
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts] [RestoreAlg.Facts]



open IsaWitness.Release.Export.L6Retry
omit [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts] [RestoreAlg.Facts] in
theorem CheckedAccess.eodCons [RestoreComposeMono.Facts] [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    {f : Form} (d : FormData f) {fs : List Form}
    (eq : fullInstance.data f = some d) (D : Bool → d.Fields → Prog)
    (casesEq : d.cases = Impl.EodCases.cases D f.seeIndex [])
    (body : ∀ {W : Footprint} {x : State} b a,
      AccessExit W x (D b a)) (rest : CheckedAccess fs) : CheckedAccess (f :: fs) := by
  intro g hg w hw
  rcases List.mem_cons.mp hg with rfl | tail
  · have can : fullInventory g = some (fullInstance.valid g d eq).toWitness := by
      unfold fullInventory IsaWitness.Forms.Api.Instance.inventory
      split
      · rename_i d' hd
        cases Option.some.inj (hd.symm.trans eq)
        rfl
      · rename_i hd
        rw [eq] at hd
        cases hd
    obtain rfl := Option.some.inj (can.symm.trans hw)
    intro W x hs hd cs hc R _ _ a
    change Case d.Fields at cs
    change cs ∈ d.cases at hc
    rw [casesEq] at hc
    simp only [Impl.EodCases.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact AccessExit.decodePrefix hd hs _ (body false a)
    · exact AccessExit.decodePrefix hd hs _ (body true a)
  · exact rest _ tail _ hw

end IsaWitness.Release.Export.L6Access
