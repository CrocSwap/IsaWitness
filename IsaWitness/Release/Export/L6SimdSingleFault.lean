/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6Faults
public import IsaWitness.Cycle.Export.L6SimdStructL5BP1

/-! # L6 D1167: Full `FaultOrder` on all 10 Vector Single-Register Load/Store forms (Row 314) -/

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.LdstKit IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.L6.L2 IsaWitness.Cycle.Proof.L6.L5A IsaWitness.Cycle.Proof.L6.L5B
open IsaWitness.Release.Export.L6Retry
open IsaWitness.Release.Export.L6Faults

namespace IsaWitness.Release.Export.L6SimdSingleFault
set_option autoImplicit false

private theorem faultArg_of_ne_take {α : Type} (s : State) (c : Call α)
    (hne : c.kind ≠ .takeException) : FaultArg s c := by
  cases c with
  | exc e =>
    cases e with
    | takeException _ _ _ _ => exact absurd rfl hne
    | _ => trivial
  | _ => trivial

private theorem callArgs_of_noTake {ks : List CallKind}
    (hno : CallKind.takeException ∉ ks) {p : Prog} (hc : p.Calls ks) :
    ∀ G, p.CallArgs @FaultArg G := by
  induction hc with
  | done => intro _; trivial
  | raise => intro _; trivial
  | setRegs _ ih => intro _; exact ih _
  | bump _ ih => intro _; exact ih _
  | skip _ ih => intro _; exact ih _
  | peek _ ih => intro _ v; exact ih v _
  | choose _ ih => intro _ v; exact ih v _
  | test _ _ ih1 ih2 => intro _; exact ⟨ih1 _, ih2 _⟩
  | call hmem _ ih =>
    intro _
    exact ⟨fun s _ => faultArg_of_ne_take s _ (fun h => hno (h ▸ hmem s)),
      fun v => ih v _⟩

private theorem eo_of_quiet {p : Prog} (hc : p.Calls []) (hr : p.Raises []) : ErrorOrder p :=
  errorOrder_of_calls_raises hc hr

private theorem eo_then_quiet {a b : Prog} (ha : a.Calls [] ∧ a.Raises [])
    (hb : b.Calls [] ∧ b.Raises []) : (a.thenProg b).Calls [] ∧ (a.thenProg b).Raises [] :=
  ⟨thenProg_calls ha.1 hb.1, thenProg_raises ha.2 hb.2⟩

private theorem eo_writeV_quiet {n : Nat} (i : Fin 32) (v : Regs → BitVec n) :
    (Impl.SimdReg.writeV i v).Calls [] ∧ (Impl.SimdReg.writeV i v).Raises [] := by
  have hc : ControlClosed (fun p => p.Calls []) :=
    { test := fun h g => .test h g, bump := fun h => .bump h }
  have hr : ControlClosed (fun p => p.Raises []) :=
    { test := fun h g => .test h g, bump := fun h => .bump h }
  refine ⟨?_, ?_⟩
  · unfold Impl.SimdReg.writeV
    exact .test (lengthSetup hc true (askEnabled hc fun _ => .choose fun _ => .setRegs .done))
      (lengthSetup hc false (askEnabled hc fun _ => .choose fun _ => .setRegs .done))
  · unfold Impl.SimdReg.writeV
    exact .test (lengthSetup hr true (askEnabled hr fun _ => .choose fun _ => .setRegs .done))
      (lengthSetup hr false (askEnabled hr fun _ => .choose fun _ => .setRegs .done))

private theorem eo_vectorPairExit_quiet (mode : VectorPairAddressing) (rn : BitVec 5)
    (addr : BitVec 64) :
    (vectorPairExit mode rn addr).Calls [] ∧ (vectorPairExit mode rn addr).Raises [] := by
  unfold vectorPairExit
  split
  · split <;> exact ⟨.setRegs speSIMDFPTail_quiet.1, .setRegs speSIMDFPTail_quiet.2⟩
  · exact speSIMDFPTail_quiet

private theorem eo_accASIMD (op : MemOp) (unpriv tagchecked : Bool)
    {k : AccessDescriptor → Prog} (h : ∀ a, ErrorOrder (k a)) :
    ErrorOrder (Std.Mem.accASIMDProg op unpriv tagchecked k) := by
  unfold Std.Mem.accASIMDProg
  exact fun _ _ => h _

private theorem eo_base (rn : BitVec 5) {k : BitVec 64 → Prog} (h : ∀ a, ErrorOrder (k a)) :
    ErrorOrder (baseProg rn k) := by
  unfold baseProg
  split
  · exact ⟨.inl ⟨fun _ h => h, fun _ => h⟩, h⟩
  · exact h

private theorem eo_vectorMemBase (first second : Nat) (op : MemOp) (rn : BitVec 5)
    (tagchecked : Bool) (adj : AccessDescriptor → AccessDescriptor)
    {k : AccessDescriptor → BitVec 64 → Prog} (h : ∀ a b, ErrorOrder (k a b)) :
    ErrorOrder (vectorMemoryBaseProg first second op rn tagchecked adj k) := by
  unfold vectorMemoryBaseProg
  exact eo_accASIMD op false tagchecked fun a => eo_base rn fun b => h (adj a) b

private theorem eo_closed : ControlClosed ErrorOrder where
  test h g := And.intro h g
  bump h := h

private theorem eo_fpen {p : Prog} (h : ErrorOrder p) : ErrorOrder (Impl.SimdAccess.checkFpen p) :=
  IsaWitness.Forms.Kit.Raises.Facts.checkFpen eo_closed h
    (fun _ => .inl ⟨fun _ h => h, fun _ => trivial⟩) trivial

private theorem eo_loadVectorThen (size : VectorTransferSize) (rt : Fin 32) (addr : BitVec 64)
    (acc : AccessDescriptor) {k : Prog} (hk : k.Calls [] ∧ k.Raises []) :
    ErrorOrder (loadVectorThen size rt addr acc k) := by
  unfold loadVectorThen
  refine .inl ⟨fun _ h => h, fun v => ?_⟩
  have hq := eo_then_quiet (eo_writeV_quiet rt (fun _ => v)) hk
  exact eo_of_quiet hq.1 hq.2

private theorem eo_storeVectorThen (size : VectorTransferSize) (rt : Fin 32) (addr : BitVec 64)
    (acc : AccessDescriptor) {k : Prog} (hk : ErrorOrder k) :
    ErrorOrder (storeVectorThen size rt addr acc k) := by
  unfold storeVectorThen
  exact fun _ => .inl ⟨fun _ h => h, fun _ => hk⟩

private theorem eo_loadVector (size : VectorTransferSize) (rt : Fin 32) (addr : BitVec 64)
    (acc : AccessDescriptor) : ErrorOrder (loadVector size rt addr acc) :=
  eo_loadVectorThen size rt addr acc speSIMDFPTail_quiet

private theorem eo_storeVector (size : VectorTransferSize) (rt : Fin 32) (addr : BitVec 64)
    (acc : AccessDescriptor) : ErrorOrder (storeVector size rt addr acc) :=
  eo_storeVectorThen size rt addr acc errorOrder_speSIMDFPTail

private theorem eo_bumps (ks : List Nat) {p : Prog} (hp : ErrorOrder p) :
    ErrorOrder (Impl.BtiStep.bumps ks p) := by
  induction ks with
  | nil => exact hp
  | cons _ _ ih => exact ih

private theorem eo_btiCases {F : Type} (E : Impl.BtiStep.ExecSpec F) (see : Int) (ks : List Nat)
    (h : ∀ x, ErrorOrder (E.prog x)) :
    ∀ cs ∈ Impl.BtiStep.cases E see ks, ∀ (real : Type) [SailReal real] x,
      ErrorOrder (cs.prog real x) := by
  intro cs hc real _ x
  simp only [Impl.BtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact .inl ⟨rfl, eo_bumps ks (h x)⟩
  · exact .inl ⟨rfl, eo_bumps ks ⟨.inl ⟨fun _ h => h, fun _ => h x⟩, h x⟩⟩

/-- All 10 vector single-register load and store forms (register-offset, unsigned-immediate,
pre/post-indexed, and unscaled immediate). -/
def formsSimdSingle : List Form :=
  [ Forms.SimdFpRegister.Ldr.form, Forms.SimdFpRegister.Str.form,
    Forms.SimdFpUnsigned.Ldr.form, Forms.SimdFpUnsigned.Str.form,
    Forms.SimdFpImmediate.LdrPost.form, Forms.SimdFpImmediate.LdrPre.form,
    Forms.SimdFpImmediate.Ldur.form, Forms.SimdFpImmediate.StrPost.form,
    Forms.SimdFpImmediate.StrPre.form, Forms.SimdFpImmediate.Stur.form ]

private theorem eo_simdSingle_data {f : Form} (d : FormData f) {fs : List Form}
    (eq : fullInstance.data f = some d)
    (hNoTake : CallKind.takeException ∉ d.calls)
    (hOrd : ∀ cs ∈ d.cases, ∀ (real : Type) [SailReal real] x, ErrorOrder (cs.prog real x))
    (rest : ∀ g ∈ fs, ∀ w : FormWitness g, fullInventory g = some w →
      CallKind.takeException ∉ w.effects.calls ∧
      ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x)) :
    ∀ g ∈ f :: fs, ∀ w : FormWitness g, fullInventory g = some w →
      CallKind.takeException ∉ w.effects.calls ∧
      ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x) := by
  intro g hg w hw
  rcases List.mem_cons.mp hg with rfl | tail
  · have can : fullInventory g = some (fullInstance.valid g d eq).toWitness := by
      unfold fullInventory IsaWitness.Forms.Api.Instance.inventory
      split
      · rename_i d' hd; cases Option.some.inj (hd.symm.trans eq); rfl
      · rename_i hd; rw [eq] at hd; cases hd
    obtain rfl := Option.some.inj (can.symm.trans hw)
    refine ⟨hNoTake, fun cs hcs real _ x => ⟨hOrd cs hcs real x, ?_⟩⟩
    exact callArgs_of_noTake hNoTake ((fullInstance.valid g d eq).toWitness.effects.calls_ok
      cs hcs real x)
  · exact rest g tail w hw

private theorem eo_regProg (load : Bool) (rn rm rt : BitVec 5) (opt : BitVec 3) (sc : BitVec 1)
    (sz : Option VectorTransferSize) :
    ErrorOrder (Forms.SimdFpRegister.registerProg load rn rm rt opt sc sz) := by
  unfold Forms.SimdFpRegister.registerProg
  cases sz with
  | none => trivial
  | some w =>
    by_cases bad : Forms.SimdFpRegister.optionInvalid opt = true
    · simp only [bad]; trivial
    · simp only [bad]
      unfold registerVectorProg vectorImmediatePrefix
      intro offset
      apply eo_bumps
      apply eo_fpen
      apply eo_vectorMemBase
      intro a b
      cases load
      · exact eo_storeVector w _ (b + offset) a
      · exact eo_loadVector w _ (b + offset) a

private theorem eo_immProg (mode : VectorImmediateMode) (load : Bool) (rt rn : BitVec 5)
    (imm : BitVec 9) (sz : Option VectorTransferSize) :
    ErrorOrder (Forms.SimdFpImmediate.immediateProg mode load rt rn imm sz) := by
  unfold Forms.SimdFpImmediate.immediateProg
  cases sz with
  | none => trivial
  | some w =>
    unfold signedVectorProg vectorImmediatePrefix
    apply eo_fpen
    apply eo_vectorMemBase
    intro a b
    cases load
    · exact eo_storeVectorThen w _ _ a
        (eo_of_quiet (eo_vectorPairExit_quiet mode.addressing rn _).1
          (eo_vectorPairExit_quiet mode.addressing rn _).2)
    · exact eo_loadVectorThen w _ _ a (eo_vectorPairExit_quiet mode.addressing rn _)

/-- **D1167 `SimdSingleFault` (Row 314)**: full `FaultOrder` (`ErrorOrder` + universal
`CallArgs @FaultArg`) on all 10 vector single-register load and store forms. -/
theorem checkedSimdSingleFault :
    ∀ f ∈ formsSimdSingle, ∀ w : FormWitness f, fullInventory f = some w →
      CallKind.takeException ∉ w.effects.calls ∧
      ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x) := by
  refine
    eo_simdSingle_data Forms.SimdFpRegister.Ldr.data rfl (by decide)
      (eo_btiCases _ _ [] fun x => eo_regProg true _ _ _ _ _ _) <|
    eo_simdSingle_data Forms.SimdFpRegister.Str.data rfl (by decide)
      (eo_btiCases _ _ [] fun x => eo_regProg false _ _ _ _ _ _) <|
    eo_simdSingle_data Forms.SimdFpUnsigned.Ldr.data rfl (by decide)
      (eo_btiCases _ _ [] fun x => by
        dsimp only [Forms.SimdFpUnsigned.Ldr.exec]
        unfold Forms.SimdFpUnsigned.Ldr.program
        split
        · trivial
        · unfold ldrVectorUProg vectorUnsignedPrefix vectorImmediatePrefix
          exact eo_fpen (eo_vectorMemBase _ _ _ _ _ _ fun a b => eo_loadVector _ _ _ a)) <|
    eo_simdSingle_data Forms.SimdFpUnsigned.Str.data rfl (by decide)
      (eo_btiCases _ _ [] fun x => by
        dsimp only [Forms.SimdFpUnsigned.Str.exec]
        unfold Forms.SimdFpUnsigned.Str.program
        split
        · trivial
        · unfold strVectorUProg vectorUnsignedPrefix vectorImmediatePrefix
          exact eo_fpen (eo_vectorMemBase _ _ _ _ _ _ fun a b => eo_storeVector _ _ _ a)) <|
    eo_simdSingle_data Forms.SimdFpImmediate.LdrPost.data rfl (by decide)
      (eo_btiCases _ _ [] fun x => eo_immProg .postIndexed true _ _ _ _) <|
    eo_simdSingle_data Forms.SimdFpImmediate.LdrPre.data rfl (by decide)
      (eo_btiCases _ _ [] fun x => eo_immProg .preIndexed true _ _ _ _) <|
    eo_simdSingle_data Forms.SimdFpImmediate.Ldur.data rfl (by decide)
      (eo_btiCases _ _ [] fun x => eo_immProg .unscaled true _ _ _ _) <|
    eo_simdSingle_data Forms.SimdFpImmediate.StrPost.data rfl (by decide)
      (eo_btiCases _ _ [] fun x => eo_immProg .postIndexed false _ _ _ _) <|
    eo_simdSingle_data Forms.SimdFpImmediate.StrPre.data rfl (by decide)
      (eo_btiCases _ _ [] fun x => eo_immProg .preIndexed false _ _ _ _) <|
    eo_simdSingle_data Forms.SimdFpImmediate.Stur.data rfl (by decide)
      (eo_btiCases _ _ [] fun x => eo_immProg .unscaled false _ _ _ _) <|
    (fun _ h => nomatch h)

end IsaWitness.Release.Export.L6SimdSingleFault
