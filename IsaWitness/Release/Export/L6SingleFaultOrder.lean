/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6Faults
public import IsaWitness.Cycle.Export.L6SimdStructL5BP1

/-! # L6 D1167: Full `FaultOrder` on all 9 Register-Offset Load/Store forms (Row 302) -/

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.LdstKit
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.L6.L2 IsaWitness.Cycle.Proof.L6.L5A IsaWitness.Cycle.Proof.L6.L5B
open IsaWitness.Release.Export.L6Retry
open IsaWitness.Release.Export.L6Faults

namespace IsaWitness.Release.Export.L6SingleFaultOrder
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

private theorem speTail_quiet : speTail.Calls [] ∧ speTail.Raises [] :=
  ⟨.test (.setRegs .done) .done, .test (.setRegs .done) .done⟩

private theorem setX_quiet (r : BitVec 5) (v : BitVec 64) {k : Prog}
    (hk : k.Calls [] ∧ k.Raises []) : (setX r v k).Calls [] ∧ (setX r v k).Raises [] :=
  ⟨.setRegs hk.1, .setRegs hk.2⟩

private theorem setBase_quiet (r : BitVec 5) (v : BitVec 64) {k : Prog}
    (hk : k.Calls [] ∧ k.Raises []) : (setBase r v k).Calls [] ∧ (setBase r v k).Raises [] := by
  unfold setBase
  split
  · exact ⟨.setRegs hk.1, .setRegs hk.2⟩
  · exact setX_quiet r v hk

private theorem wbTail_quiet (rn : BitVec 5) (wb wbU : Bool) (addr : BitVec 64) :
    (wbTail rn wb wbU addr).Calls [] ∧ (wbTail rn wb wbU addr).Raises [] := by
  unfold wbTail
  split
  · split
    · exact ⟨.choose fun _ => (setBase_quiet rn _ speTail_quiet).1,
        .choose fun _ => (setBase_quiet rn _ speTail_quiet).2⟩
    · exact setBase_quiet rn addr speTail_quiet
  · exact speTail_quiet

private theorem eo_accGPR (op : MemOp) (na unpriv tc : Bool)
    {k : AccessDescriptor → Prog} (h : ∀ a, ErrorOrder (k a)) :
    ErrorOrder (Std.Mem.accGPRProg op na unpriv tc k) := by
  unfold Std.Mem.accGPRProg
  exact fun _ _ => h _

private theorem eo_base (rn : BitVec 5) {k : BitVec 64 → Prog} (h : ∀ a, ErrorOrder (k a)) :
    ErrorOrder (baseProg rn k) := by
  unfold baseProg
  split
  · exact ⟨.inl ⟨fun _ h => h, fun _ => h⟩, h⟩
  · exact h

private theorem eo_storeData (dsz : Nat) (rt : BitVec 5) (rtU : Bool)
    {k : BitVec dsz → Prog} (h : ∀ v, ErrorOrder (k v)) :
    ErrorOrder (storeDataProg dsz rt rtU k) := by
  unfold storeDataProg
  split
  · exact fun _ => h _
  · exact fun _ => h _

private theorem eo_bumps (ks : List Nat) {p : Prog} (hp : ErrorOrder p) :
    ErrorOrder (Impl.BtiStep.bumps ks p) := by
  induction ks with
  | nil => exact hp
  | cons _ _ ih => exact ih

private theorem eo_eodW (b : Bool) {p : Prog} (hp : ErrorOrder p) :
    ErrorOrder (Impl.EodCases.eodW b p) := by
  cases b
  · exact hp
  · exact ⟨.inl ⟨fun _ h => h, fun _ => hp⟩, hp⟩

private theorem eo_eodCases {F : Type} (D : Bool → F → Prog) (see : Int) (ks : List Nat)
    (h : ∀ b x, ErrorOrder (D b x)) :
    ∀ cs ∈ Impl.EodCases.cases D see ks, ∀ (real : Type) [SailReal real] x,
      ErrorOrder (cs.prog real x) := by
  intro cs hc real _ x
  simp only [Impl.EodCases.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact .inl ⟨rfl, eo_bumps ks (h false x)⟩
  · exact .inl ⟨rfl, eo_bumps ks (h true x)⟩

private theorem eo_regDecode (ok b : Bool) (ks : List Nat) {p : Prog} (hp : ErrorOrder p) :
    ErrorOrder (regDecode ok b ks p) := by
  unfold regDecode
  split
  · exact eo_bumps ks (eo_eodW b hp)
  · exact eo_eodW b (by unfold undefProg; trivial)

private theorem eo_regLoad (dsz rsz : Nat) (sg : Bool) (rn rt rm : BitVec 5)
    (ext : ExtendType) (sh : Nat) :
    ErrorOrder (regLoadProg dsz rsz sg rn rt rm ext sh) := by
  unfold regLoadProg
  intro _
  apply eo_bumps
  unfold loadProg
  apply eo_accGPR
  intro acc
  apply eo_base
  intro base
  refine .inl ⟨fun _ h => h, fun d => ?_⟩
  exact errorOrder_of_calls_raises (setX_quiet _ _ (wbTail_quiet _ _ _ _)).1
    (setX_quiet _ _ (wbTail_quiet _ _ _ _)).2

private theorem eo_regStore (dsz : Nat) (rn rt rm : BitVec 5)
    (ext : ExtendType) (sh : Nat) :
    ErrorOrder (regStoreProg dsz rn rt rm ext sh) := by
  unfold regStoreProg
  intro _
  apply eo_bumps
  unfold storeProg
  apply eo_accGPR
  intro acc
  apply eo_base
  intro base
  apply eo_storeData
  intro d
  refine .inl ⟨fun _ h => h, fun _ => ?_⟩
  exact errorOrder_of_calls_raises (wbTail_quiet _ _ _ _).1 (wbTail_quiet _ _ _ _).2

/-- All 9 register-offset load and store forms (LDR, LDRB, LDRH, LDRSB, LDRSH, LDRSW,
STR, STRB, STRH). -/
def formsRegLoadStore : List Form :=
  [ Forms.LoadStore.LdrReg.form, Forms.LoadStore.LdrbReg.form, Forms.LoadStore.LdrhReg.form,
    Forms.LoadStore.LdrsbReg.form, Forms.LoadStore.LdrshReg.form, Forms.LoadStore.LdrswReg.form,
    Forms.LoadStore.StrReg.form, Forms.LoadStore.StrbReg.form, Forms.LoadStore.StrhReg.form ]

private theorem fo_cons {f : Form} (d : FormData f) {fs : List Form}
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

/-- **D1167 `SingleFaultOrder` (Row 302)**: full `FaultOrder` (`ErrorOrder` + universal
`CallArgs @FaultArg`) on all 9 register-offset load and store forms. -/
theorem checkedSingleFaultOrder :
    ∀ f ∈ formsRegLoadStore, ∀ w : FormWitness f, fullInventory f = some w →
      CallKind.takeException ∉ w.effects.calls ∧
      ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x) := by
  refine
    fo_cons Forms.LoadStore.LdrReg.data rfl (by decide)
      (eo_eodCases _ _ [] fun _ _ => eo_regDecode _ _ _ (eo_regLoad _ _ _ _ _ _ _ _)) <|
    fo_cons Forms.LoadStore.LdrbReg.data rfl (by decide)
      (eo_eodCases _ _ [] fun _ _ => eo_regDecode _ _ _ (eo_regLoad _ _ _ _ _ _ _ _)) <|
    fo_cons Forms.LoadStore.LdrhReg.data rfl (by decide)
      (eo_eodCases _ _ [] fun _ _ => eo_regDecode _ _ _ (eo_regLoad _ _ _ _ _ _ _ _)) <|
    fo_cons Forms.LoadStore.LdrsbReg.data rfl (by decide)
      (eo_eodCases _ _ [] fun _ _ => eo_regDecode _ _ _ (eo_regLoad _ _ _ _ _ _ _ _)) <|
    fo_cons Forms.LoadStore.LdrshReg.data rfl (by decide)
      (eo_eodCases _ _ [] fun _ _ => eo_regDecode _ _ _ (eo_regLoad _ _ _ _ _ _ _ _)) <|
    fo_cons Forms.LoadStore.LdrswReg.data rfl (by decide)
      (eo_eodCases _ _ [] fun _ _ => eo_regDecode _ _ _ (eo_regLoad _ _ _ _ _ _ _ _)) <|
    fo_cons Forms.LoadStore.StrReg.data rfl (by decide)
      (eo_eodCases _ _ [] fun _ _ => eo_regDecode _ _ _ (eo_regStore _ _ _ _ _ _)) <|
    fo_cons Forms.LoadStore.StrbReg.data rfl (by decide)
      (eo_eodCases _ _ [] fun _ _ => eo_regDecode _ _ _ (eo_regStore _ _ _ _ _ _)) <|
    fo_cons Forms.LoadStore.StrhReg.data rfl (by decide)
      (eo_eodCases _ _ [] fun _ _ => eo_regDecode _ _ _ (eo_regStore _ _ _ _ _ _)) <|
    (fun _ h => nomatch h)

end IsaWitness.Release.Export.L6SingleFaultOrder
