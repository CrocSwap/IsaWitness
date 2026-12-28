/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.Direct
public import IsaWitness.Forms.Export.CallsWalk

@[expose] public section
open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Forms.Impl
open IsaWitness.Release.Export.SvcOnly
set_option autoImplicit false

namespace IsaWitness.Release.Export.SvcOnly.DirectKit.Rules
section


theorem done {cs : List CallKind} : Prog.Direct cs .done := .done
theorem setRegs {cs : List CallKind} {g fp} {k : Prog} (h : k.Direct cs) :
    (Prog.setRegs g fp k).Direct cs := .setRegs h
theorem bump {cs : List CallKind} {site} {k : Prog} (h : k.Direct cs) :
    (Prog.bump site k).Direct cs := .bump h
theorem skip {cs : List CallKind} {ks} {k : Prog} (h : k.Direct cs) :
    (Prog.skip ks k).Direct cs := .skip h
theorem peek {cs : List CallKind} {α : Type} {f : Model.Regs → α} {k : α → Prog}
    (h : ∀ v, (k v).Direct cs) : (Prog.peek f k).Direct cs := .peek h
theorem choose {cs : List CallKind} {α : Type} {site} {u : Undef α} {k : α → Prog}
    (h : ∀ v, (k v).Direct cs) : (Prog.choose site u k).Direct cs := .choose h
theorem test {cs : List CallKind} {c} {t e : Prog} (ht : t.Direct cs) (he : e.Direct cs) :
    (Prog.test c t e).Direct cs := .test ht he
theorem call {cs : List CallKind} {α : Type} {c : State → Call α} {k : α → Prog}
    (hc : ∀ s, (c s).kind ∈ cs) (hd : ∀ s, directArg s (c s)) (h : ∀ v, (k v).Direct cs) :
    (Prog.call c k).Direct cs := .call (fun s => ⟨hc s, hd s⟩) h
theorem raise {cs : List CallKind} {e} : (Prog.raise e).Direct cs := .raise

theorem closed (cs : List CallKind) : IsaWitness.Forms.Impl.SimdControlFacts.ControlClosed (fun p => Prog.Direct cs p) :=
  ⟨fun ht he => .test ht he, fun h => .bump h⟩


theorem askEL2 {cs : List CallKind} {k : Bool → Prog} (h : ∀ b, (k b).Direct cs) :
    (IsaWitness.Forms.Impl.SimdAccess.askEL2 k).Direct cs :=
  IsaWitness.Forms.Impl.SimdControlFacts.askEL2 (closed cs) h
theorem askHost {cs : List CallKind} {k : Bool → Prog} (h : ∀ b, (k b).Direct cs) :
    (IsaWitness.Forms.Impl.SimdAccess.askHost k).Direct cs :=
  IsaWitness.Forms.Impl.SimdControlFacts.askHost (closed cs) h
theorem askFullA64 {cs : List CallKind} {k : Bool → Prog} (h : ∀ b, (k b).Direct cs) :
    (IsaWitness.Forms.Impl.SimdAccess.askFullA64 k).Direct cs :=
  IsaWitness.Forms.Impl.SimdControlFacts.askFullA64 (closed cs) h
theorem askEL0Mode {cs : List CallKind} {k : Bool → Prog} (h : ∀ b, (k b).Direct cs) :
    (IsaWitness.Forms.Impl.VectorEnable.askEL0Mode k).Direct cs :=
  IsaWitness.Forms.Impl.SimdControlFacts.askEL0Mode (closed cs) h
theorem queryMode {cs : List CallKind} (stream : Bool) {k : Bool → Prog}
    (h : ∀ b, (k b).Direct cs) : (IsaWitness.Forms.Impl.VectorEnable.queryMode stream k).Direct cs :=
  IsaWitness.Forms.Impl.SimdControlFacts.queryMode (closed cs) stream h
theorem askEnabled {cs : List CallKind} {k : Bool → Prog} (h : ∀ b, (k b).Direct cs) :
    (IsaWitness.Forms.Impl.VectorEnable.askEnabled k).Direct cs :=
  IsaWitness.Forms.Impl.SimdControlFacts.askEnabled (closed cs) h
theorem lengthSetup {cs : List CallKind} (stream : Bool) {p : Prog} (h : p.Direct cs) :
    (IsaWitness.Forms.Impl.SimdLength.lengthSetup stream p).Direct cs :=
  IsaWitness.Forms.Impl.SimdControlFacts.lengthSetup (closed cs) stream h
theorem fpTrap {cs : List CallKind} (el : BitVec 2) (hf : CallKind.fpAccessTrap ∈ cs) :
    (IsaWitness.Forms.Impl.SimdAccess.fpTrap el).Direct cs :=
  .call (fun _ => ⟨hf, trivial⟩) (fun _ => .done)
theorem undef {cs : List CallKind} : (Prog.raise (fun _ => .Error_Undefined ())).Direct cs :=
  .raise
theorem streamingTrap {cs : List CallKind} (ht : CallKind.takeException ∈ cs) :
    IsaWitness.Forms.Impl.SimdAccess.streamingTrap.Direct cs :=
  IsaWitness.Forms.Kit.Raises.Facts.streamingTrap (closed cs) (fun _ => by
    unfold IsaWitness.Forms.Impl.SimdAccess.enterStreamingTrap
    exact .choose fun _ => .choose fun _ => .choose fun _ => .call (fun _ =>
      ⟨ht, by unfold directArg; refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h⟩) fun _ => .done)
theorem checkEL3 {cs : List CallKind} {p : Prog} (h : p.Direct cs)
    (hf : CallKind.fpAccessTrap ∈ cs) : (IsaWitness.Forms.Impl.SimdAccess.checkEL3 p).Direct cs :=
  IsaWitness.Forms.Impl.SimdControlFacts.checkEL3 (closed cs) h (fun el => fpTrap el hf) undef
theorem checkCptr {cs : List CallKind} {p : Prog} (h : p.Direct cs)
    (hf : CallKind.fpAccessTrap ∈ cs) : (IsaWitness.Forms.Impl.SimdAccess.checkCptr p).Direct cs :=
  IsaWitness.Forms.Kit.Raises.Facts.checkCptr (closed cs) h (fun el => fpTrap el hf) undef
theorem checkFpen {cs : List CallKind} {p : Prog} (h : p.Direct cs)
    (hf : CallKind.fpAccessTrap ∈ cs) : (IsaWitness.Forms.Impl.SimdAccess.checkFpen p).Direct cs :=
  IsaWitness.Forms.Kit.Raises.Facts.checkFpen (closed cs) h (fun el => fpTrap el hf) undef
theorem checkStreaming {cs : List CallKind} {p : Prog} (h : p.Direct cs)
    (ht : CallKind.takeException ∈ cs) : (IsaWitness.Forms.Impl.SimdAccess.checkStreaming p).Direct cs :=
  IsaWitness.Forms.Kit.Raises.Facts.checkStreaming (closed cs) h (streamingTrap ht)
theorem checkAdvSimd {cs : List CallKind} {p : Prog} (h : p.Direct cs)
    (hf : CallKind.fpAccessTrap ∈ cs) (ht : CallKind.takeException ∈ cs) :
    (IsaWitness.Forms.Impl.SimdAccess.checkAdvSimd p).Direct cs :=
  checkFpen (checkStreaming h ht) hf
theorem bumps {cs : List CallKind} (sites : List Nat) {p : Prog} (h : p.Direct cs) :
    (sites.foldr Prog.bump p).Direct cs :=
  (closed cs).bumps sites h

theorem eodW {cs : List CallKind} {p : Prog} (bti : Bool) (h : p.Direct cs)
    (hb : bti = true → CallKind.branchTargetException ∈ cs) : (IsaWitness.Forms.Impl.EodCases.eodW bti p).Direct cs := by
  cases bti
  · exact h
  · exact .test (.call (fun _ => ⟨hb rfl, trivial⟩) fun _ => h) h

theorem cuStep {cs : List CallKind} (site : Nat) (overlap bti : Bool) (k : Bool → Prog)
    (h : ∀ b, (k b).Direct cs) (hb : bti = true → CallKind.branchTargetException ∈ cs) :
    (IsaWitness.Forms.Impl.LdstKit.ExclStoreCU.cuStep site overlap bti k).Direct cs := by
  cases overlap
  · exact h false
  · unfold IsaWitness.Forms.Impl.LdstKit.ExclStoreCU.cuStep
    refine .choose fun rank => ?_
    cases IsaWitness.Forms.Impl.LdstKit.pairAction rank <;> first | exact h _ | exact eodW bti .raise hb

theorem rangeProgram {cs : List CallKind} {α : Type} (count : Nat)
    (step : Nat → α → (α → Prog) → Prog) (accum : α) (next : α → Prog)
    (each : ∀ i a k, (∀ v, (k v).Direct cs) → (step i a k).Direct cs)
    (finish : ∀ a, (next a).Direct cs) :
    (IsaWitness.Forms.Impl.RangeTransfer.program count step accum next).Direct cs :=
  IsaWitness.Forms.Impl.RangeTransfer.program_property (fun p => p.Direct cs) count step accum next each finish

theorem thenProg {cs : List CallKind} {p q : Prog} (hp : p.Direct cs) (hq : q.Direct cs) :
    (IsaWitness.Forms.Impl.Prog.thenProg p q).Direct cs := by
  induction hp with
  | done => exact hq
  | setRegs _ ih => exact .setRegs ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose _ ih => exact .choose ih
  | test _ _ iht ihe => exact .test iht ihe
  | call hc _ ih => exact .call hc ih
  | raise => exact .raise

end
end IsaWitness.Release.Export.SvcOnly.DirectKit.Rules

namespace IsaWitness.Release.Export.SvcOnly.DirectKit.Heads
section
open IsaWitness.Release.Export.SvcOnly.DirectKit.Rules

theorem storeWith {cs : List CallKind} (i : Fin 32) {n : Nat} (value : State → BitVec n)
    (vlen : Model.Regs → Int) : (IsaWitness.Forms.Impl.SimdReg.storeWith i value vlen).Direct cs :=
  choose fun _ => setRegs done

theorem testRegs {cs : List CallKind} {c : Model.Regs → Bool} {yes no : Prog} (hy : yes.Direct cs)
    (hn : no.Direct cs) : (IsaWitness.Forms.Impl.SimdAccess.testRegs c yes no).Direct cs :=
  test hy hn

theorem writeV {cs : List CallKind} {n : Nat} (i : Fin 32) (value : Model.Regs → BitVec n) :
    (IsaWitness.Forms.Impl.SimdReg.writeV i value).Direct cs := by
  unfold IsaWitness.Forms.Impl.SimdReg.writeV
  exact testRegs (lengthSetup _ (askEnabled fun _ => storeWith _ _ _))
    (lengthSetup _ (askEnabled fun _ => storeWith _ _ _))

theorem vectorResultProg {cs : List CallKind} {n : Nat} (sites : List Nat) (dst : Fin 32)
    (value : Model.Regs → BitVec n) (hf : CallKind.fpAccessTrap ∈ cs)
    (ht : CallKind.takeException ∈ cs) : (IsaWitness.Forms.Impl.VectorResult.prog sites dst value).Direct cs :=
  checkAdvSimd (bumps sites (writeV dst value)) hf ht

theorem gprResultProg {cs : List CallKind} (draws : List Nat) (dst : BitVec 5)
    (value : Model.Regs → BitVec 64) : (IsaWitness.Forms.Impl.GprResult.prog draws dst value).Direct cs :=
  bumps draws (setRegs done)

theorem featureWrap {cs : List CallKind} {F : Type} (f : Model.Feature)
    {spec : IsaWitness.Forms.Impl.BtiStep.ExecSpec F} (h : ∀ x, (spec.prog x).Direct cs) (x : F) :
    ((IsaWitness.Forms.Impl.FeatureProgram.wrap f spec).prog x).Direct cs :=
  test (h x) undef

theorem decodePrefix {cs : List CallKind} (see : Int) (ks : List Nat) {p : Prog}
    (h : p.Direct cs) : (IsaWitness.Forms.Impl.BtiStep.decodePrefix see ks p).Direct cs :=
  setRegs (bumps ks h)

end
end IsaWitness.Release.Export.SvcOnly.DirectKit.Heads

namespace IsaWitness.Release.Export.SvcOnly.DirectKit.Fp
section
open IsaWitness.Release.Export.SvcOnly.DirectKit.Rules

theorem processException {cs : List CallKind} (except : Model.FPExc) (fpcr : BitVec 64) {k : Prog}
    (h : k.Direct cs) (ht : CallKind.takeException ∈ cs) :
    (IsaWitness.Forms.Impl.Forms.ScalarFP.processException except fpcr k).Direct cs := by
  have signal : (IsaWitness.Forms.Impl.Forms.ScalarFP.skipTrap k).Direct cs := .choose fun _ => h
  have sticky : (IsaWitness.Forms.Impl.Forms.ScalarFP.setFlag except k).Direct cs := .setRegs h
  apply bump
  unfold IsaWitness.Forms.Impl.Forms.ScalarFP.exceptionGate
  cases IsaWitness.Forms.Impl.Forms.ScalarFP.trapEnabled except fpcr
  · exact sticky
  · refine .test (askFullA64 fun full => ?_) signal
    cases full
    · exact sticky
    · exact signal

theorem lower {cs : List CallKind} {α : Type} {m : IsaWitness.Forms.Impl.Forms.ScalarFP.Effects α} {k : α → Prog}
    (tail : ∀ a, (k a).Direct cs) (ht : CallKind.takeException ∈ cs) :
    (m.lower k).Direct cs := by
  induction m with
  | pure a => exact tail a
  | alternate next ih =>
    simp only [IsaWitness.Forms.Impl.Forms.ScalarFP.Effects.lower]
    exact .peek fun b => ih b
  | query control next ih =>
    simp only [IsaWitness.Forms.Impl.Forms.ScalarFP.Effects.lower]
    cases control <;> simp only [IsaWitness.Forms.Impl.Forms.ScalarFP.ControlQuery.lower]
    · exact ih false
    · exact .peek fun b => ih b
    · exact askFullA64 fun b => ih b
  | ufc next ih =>
    simp only [IsaWitness.Forms.Impl.Forms.ScalarFP.Effects.lower]
    exact .setRegs ih
  | tinyRound fpexc next ih =>
    simp only [IsaWitness.Forms.Impl.Forms.ScalarFP.Effects.lower]
    cases fpexc
    · exact ih
    · exact .setRegs ih
  | bump site next ih =>
    simp only [IsaWitness.Forms.Impl.Forms.ScalarFP.Effects.lower]
    exact .bump ih
  | choose site generator h recorded next ih =>
    simp only [IsaWitness.Forms.Impl.Forms.ScalarFP.Effects.lower]
    exact .choose fun a => ih a
  | fpException except fpcr next ih =>
    simp only [IsaWitness.Forms.Impl.Forms.ScalarFP.Effects.lower]
    exact processException except fpcr ih ht
  | raise e =>
    simp only [IsaWitness.Forms.Impl.Forms.ScalarFP.Effects.lower]
    exact .raise

end
end IsaWitness.Release.Export.SvcOnly.DirectKit.Fp
