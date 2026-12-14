/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IsaWitness.Forms.Table.SeeCleanData
public import IsaWitness.Forms.Table.Calls

/-!
# `EsbFormOk` form-level facts over all 785 forms in `fullData` (D1009)

Proves:
1. `nonUserSys_noUserSys`: every form outside the 7 `userSysForms` has `CallKind.userSys ∉ d.calls`.
2. `callArgs_notEsb_of_noUserSys`: any program whose calls avoid `CallKind.userSys` satisfies
   `CallArgs NotEsbCallF`.
3. `userSys_nonEsb_notEsbCall`: all 6 non-ESB forms in `userSysForms` (`Wfe`, `Sevl`, `Wfi`,
   `Chkfeat`, `Hint`, `Csdb`) satisfy `d.AllProgs (·.CallArgs NotEsbCallF (fun _ => True))`.
4. `esb_encode_eq` + `esb_writes_calls`: `Forms.System.Esb.data` encodes `0xD503221F#32` and
   has concrete `writes`/`calls` so `EsbAvoid` is `by decide`.
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Table.EsbFormOk
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Forms.Table.SeeCleanData
open IsaWitness.Forms.Impl

@[expose] public section

/-- The call is not the hint-`ESB` call (identical to `Cycle.Proof.NotEsbCall`). -/
def NotEsbCallF : ∀ {α : Type}, State → Call α → Prop
  | _, _, .userSys (.hint .SystemHintOp_ESB) => False
  | _, _, _ => True

/-- The 7 forms in `fullData` whose `FormData.calls` includes `CallKind.userSys`. -/
def userSysForms : List Form :=
  [.esb_aarch64_instrs_system_hints,
   .wfe_aarch64_instrs_system_hints,
   .sevl_aarch64_instrs_system_hints,
   .wfi_aarch64_instrs_system_hints,
   .chkfeat_aarch64_instrs_system_hints,
   .hint_aarch64_instrs_system_hints,
   .csdb_aarch64_instrs_system_hints]

end

private theorem allForms_mem (f : Form) : f ∈ allForms := by
  have hlt : f.ctorIdx < 786 := by cases f <;> decide
  have hmap : allForms.map Form.ctorIdx = List.range 786 := by decide +kernel
  have h : f.ctorIdx ∈ allForms.map Form.ctorIdx := hmap ▸ List.mem_range.2 hlt
  obtain ⟨g, hg, heq⟩ := List.mem_map.1 h
  have : g = f := by
    have h1 := Form.ofNat_ctorIdx g
    have h2 := Form.ofNat_ctorIdx f
    rw [heq] at h1
    exact h1.symm.trans h2
  exact this ▸ hg

private noncomputable def checkNonUserSys (f : Form) : Bool :=
  match fullData f with
  | none => true
  | some d => decide (f ∈ userSysForms) || !decide (CallKind.userSys ∈ d.calls)

private theorem checkNonUserSys_all : allForms.all checkNonUserSys = true := by
  decide +kernel

private theorem callArgs_notEsb_bumps (ks : List Nat) {p : Prog}
    (hp : ∀ {G : Regs → Prop}, p.CallArgs NotEsbCallF G) :
    ∀ {G : Regs → Prop}, (Std.BtiStep.bumps ks p).CallArgs NotEsbCallF G := by
  induction ks with
  | nil => intro G; exact hp
  | cons _ _ ih => intro G; exact ih

private theorem callArgs_notEsb_decodePrefix (see : Int) (ks : List Nat) {p : Prog}
    (hp : ∀ {G : Regs → Prop}, p.CallArgs NotEsbCallF G) :
    ∀ {G : Regs → Prop}, (Std.BtiStep.decodePrefix see ks p).CallArgs NotEsbCallF G :=
  fun {_} => callArgs_notEsb_bumps ks hp

private theorem callArgs_notEsb_eodW (bti : Bool) {p : Prog}
    (hp : ∀ {G : Regs → Prop}, p.CallArgs NotEsbCallF G) :
    ∀ {G : Regs → Prop}, (Impl.EodCases.eodW bti p).CallArgs NotEsbCallF G := by
  intro G
  unfold Impl.EodCases.eodW
  cases bti
  · exact hp
  · exact ⟨⟨fun _ _ => trivial, fun _ => hp⟩, hp⟩

private theorem callArgs_notEsb_btiCases {F : Type} (exec : Impl.BtiStep.ExecSpec F)
    (see : Int) (ks : List Nat)
    (hp : ∀ x {G : Regs → Prop}, (exec.prog x).CallArgs NotEsbCallF G) :
    ∀ c ∈ Impl.BtiStep.cases exec see ks, ∀ (real : Type) [SailReal real] (x : F),
      (c.prog real x).CallArgs NotEsbCallF (fun _ => True) := by
  intro c hc real _ x
  simp only [Impl.BtiStep.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩
  · exact callArgs_notEsb_decodePrefix see ks (hp x)
  · refine callArgs_notEsb_decodePrefix see ks ?_
    intro G
    exact ⟨⟨fun _ _ => trivial, fun _ => hp x⟩, hp x⟩

private theorem callArgs_notEsb_hintCall {op : ArmFull.SystemHintOp}
    (hne : op ≠ .SystemHintOp_ESB) {G : Regs → Prop} :
    (Prog.call (fun _ => Call.userSys (.hint op)) fun _ => Prog.done).CallArgs
      NotEsbCallF G := by
  refine ⟨fun _ _ => ?_, fun _ => trivial⟩
  cases op with
  | SystemHintOp_ESB => exact absurd rfl hne
  | _ => trivial

private theorem notEsb_Wfe :
    Forms.System.Wfe.data.AllProgs (·.CallArgs NotEsbCallF (fun _ => True)) := by
  refine callArgs_notEsb_btiCases _ _ _ fun _ {_} => ?_
  exact callArgs_notEsb_hintCall (by intro h; cases h)

private theorem notEsb_Sevl :
    Forms.System.Sevl.data.AllProgs (·.CallArgs NotEsbCallF (fun _ => True)) := by
  refine callArgs_notEsb_btiCases _ _ _ fun _ {_} => ?_
  exact callArgs_notEsb_hintCall (by intro h; cases h)

private theorem notEsb_Wfi :
    Forms.System.Wfi.data.AllProgs (·.CallArgs NotEsbCallF (fun _ => True)) := by
  refine callArgs_notEsb_btiCases _ _ _ fun _ {_} => ?_
  exact callArgs_notEsb_hintCall (by intro h; cases h)

private theorem notEsb_Csdb :
    Forms.System.Csdb.data.AllProgs (·.CallArgs NotEsbCallF (fun _ => True)) := by
  refine callArgs_notEsb_btiCases _ _ _ fun _ {_} => ?_
  exact callArgs_notEsb_hintCall (by intro h; cases h)

private theorem notEsb_Chkfeat :
    Forms.System.Chkfeat.data.AllProgs (·.CallArgs NotEsbCallF (fun _ => True)) := by
  refine callArgs_notEsb_btiCases _ _ _ fun _ {_} => ?_
  unfold Forms.System.FeatureHints.exec Forms.System.FeatureHints.completion
  exact ⟨callArgs_notEsb_hintCall (by intro h; cases h), trivial⟩

private theorem notEsb_Hint :
    Forms.System.Hint.data.AllProgs (·.CallArgs NotEsbCallF (fun _ => True)) := by
  intro c hc real _ x
  simp only [Forms.System.Hint.data, Impl.EodCases.cases] at hc
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
  · dsimp only [Impl.EodCases.caseB]
    refine callArgs_notEsb_decodePrefix _ _ ?_
    intro G
    unfold Forms.System.Hint.body
    have hnot : ∀ op, Forms.System.Hint.kind x.CRm x.op2 = .call op →
        op ≠ .SystemHintOp_ESB := by
      intro op hkind
      unfold Forms.System.Hint.kind at hkind
      split at hkind <;> cases hkind <;> (intro h; cases h)
    cases hk : Forms.System.Hint.kind x.CRm x.op2 with
    | nop => exact callArgs_notEsb_eodW _ (p := Prog.done) (fun {_} => trivial)
    | call op =>
      exact callArgs_notEsb_eodW _ (fun {_} => callArgs_notEsb_hintCall (hnot op hk))
    | feat _ =>
      refine ⟨callArgs_notEsb_eodW _ (p := Prog.done) (fun {_} => trivial),
        callArgs_notEsb_eodW _ (fun {_} => ?_)⟩
      unfold Forms.System.Hint.skipped; trivial
    | see _ => trivial
    | unalloc =>
      refine callArgs_notEsb_eodW _ (fun {_} => ?_)
      unfold Forms.System.Hint.skipped; trivial

public section

/-- Every form outside `userSysForms` has `CallKind.userSys ∉ d.calls`. -/
theorem nonUserSys_noUserSys (f : Form) (d : FormData f) (hd : fullData f = some d)
    (hNU : f ∉ userSysForms) : CallKind.userSys ∉ d.calls := by
  have h := List.all_eq_true.1 checkNonUserSys_all f (allForms_mem f)
  unfold checkNonUserSys at h
  rw [hd] at h
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not] at h
  exact h.resolve_left hNU

/-- Any program whose calls avoid `CallKind.userSys` satisfies `CallArgs NotEsbCallF`. -/
theorem callArgs_notEsb_of_noUserSys {cs : List CallKind} (h : CallKind.userSys ∉ cs) :
    ∀ {p : Prog}, p.Calls cs → ∀ {G : Regs → Prop}, p.CallArgs NotEsbCallF G := by
  intro p hC
  induction hC with
  | done => intro _; trivial
  | setRegs _ ih => intro _; exact ih
  | bump _ ih => intro _; exact ih
  | skip _ ih => intro _; exact ih
  | peek _ ih => intro _ v; exact ih v
  | choose _ ih => intro _ v; exact ih v
  | test _ _ iht ihe => intro _; exact ⟨iht, ihe⟩
  | @call _ c _ hk _ ih =>
    intro _
    refine ⟨fun u _ => ?_, fun v => ih v⟩
    have hm := hk u
    cases hc : c u with
    | userSys op =>
      cases op with
      | hint op' =>
        rw [hc] at hm
        exact absurd hm h
      | _ => trivial
    | _ => trivial
  | raise => intro _; trivial

/-- Every non-ESB form in `userSysForms` satisfies `CallArgs NotEsbCallF`. -/
theorem userSys_nonEsb_notEsbCall (f : Form) (d : FormData f) (hd : fullData f = some d)
    (hU : f ∈ userSysForms) (hne : f ≠ .esb_aarch64_instrs_system_hints) :
    d.AllProgs (·.CallArgs NotEsbCallF (fun _ => True)) := by
  simp only [userSysForms, List.mem_cons, List.not_mem_nil, or_false] at hU
  rcases hU with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  · cases hd; exact notEsb_Wfe
  · cases hd; exact notEsb_Sevl
  · cases hd; exact notEsb_Wfi
  · cases hd; exact notEsb_Chkfeat
  · cases hd; exact notEsb_Hint
  · cases hd; exact notEsb_Csdb

/-- `Forms.System.Esb.data` encodes `0xD503221F#32`. -/
theorem esb_encode_eq (d : FormData .esb_aarch64_instrs_system_hints)
    (hd : fullData .esb_aarch64_instrs_system_hints = some d) (x : d.Fields) :
    d.encode x = 0xD503221F#32 := by
  cases hd
  rfl

/-- `Forms.System.Esb.data` writes and calls lists (for `EsbAvoid` by `decide`). -/
theorem esb_writes_calls (d : FormData .esb_aarch64_instrs_system_hints)
    (hd : fullData .esb_aarch64_instrs_system_hints = some d) :
    d.writes = (UserView.userLocs ++ [.bInt .SEE]) ∧
    d.calls = [.branchTargetException, .userSys] := by
  cases hd
  exact ⟨rfl, rfl⟩

end

end IsaWitness.Forms.Table.EsbFormOk
