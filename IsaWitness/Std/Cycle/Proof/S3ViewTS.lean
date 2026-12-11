/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Std.Cycle.Proof.S3TerminalCallStrict
import all IsaWitness.Std.Cycle.Proof.S3TerminalCallStrict
public import IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Proof.S3PartTaken

/-!
# S3 (c): census field 4 from the view census

Census field 4 is `ViewQuietTS entryReadLocs PartTakenTerm`. The terminal calls (`PartTakenTerm`) are the
`.sys (.writePState ..)` and `.userSys (.read|.write|.msrImm|.keyed|.hint ..)` calls, whose kinds are `.sys` and
`.userSys`. A program whose declared calls avoid both kinds has no terminal call, so its `ViewQuiet` proof is a
`ViewQuietTS` proof with every call non-terminal (`vts_of_calls`).
-/

open Sail ArmFull IsaWitness.Std

namespace IsaWitness.Std.Cycle.Proof.S3ViewTS

/-- A call whose kind is neither `.sys` nor `.userSys` is not terminal. -/
public theorem not_term_of_kind {α : Type} {cs : List CallKind} (hsys : CallKind.sys ∉ cs)
    (hus : CallKind.userSys ∉ cs) (c : Call α) (hc : c.kind ∈ cs) : ¬ PartTakenTerm c := by
  cases c with
  | sys op => cases op <;> simp_all [PartTakenTerm, Call.kind]
  | userSys op => cases op <;> simp_all [PartTakenTerm, Call.kind]
  | _ => simp [PartTakenTerm]

/-- `PartTakenTerm` as a Boolean, exposed so that `rfl` decides it at concrete calls. -/
@[expose] public def termB : ∀ {α : Type}, Call α → Bool
  | _, .sys (.writePState _ _) => true
  | _, .sys (.read _ _ _ _ _ _) => true
  | _, .sys (.write _ _ _ _ _ _) => true
  | _, .userSys (.read _ _) => true
  | _, .userSys (.write _ _) => true
  | _, .userSys (.msrImm _ _ _ _ _) => true
  | _, .userSys (.keyed _ _) => true
  | _, .userSys (.hint _) => true
  | _, _ => false

public theorem term_of_termB {α : Type} (c : Call α) (h : termB c = true) : PartTakenTerm c := by
  cases c with
  | sys op => cases op <;> simp_all [termB, PartTakenTerm]
  | userSys op => cases op <;> simp_all [termB, PartTakenTerm]
  | _ => simp [termB] at h

public theorem not_term_of_termB {α : Type} (c : Call α) (h : termB c = false) : ¬ PartTakenTerm c := by
  cases c with
  | sys op => cases op <;> simp_all [termB, PartTakenTerm]
  | userSys op => cases op <;> simp_all [termB, PartTakenTerm]
  | _ => simp [PartTakenTerm]

/-- **View census to census field 4**, for programs without `.sys`/`.userSys` calls. -/
public theorem vts_of_calls {R : List Loc} {cs : List CallKind} (hsys : CallKind.sys ∉ cs)
    (hus : CallKind.userSys ∉ cs) {p : Prog} (h : p.Calls cs) : p.ViewQuiet R → p.ViewQuietTS R PartTakenTerm := by
  induction h with
  | done => intro _; exact Prog.ViewQuietTS.done
  | setRegs _ ih =>
    intro hv
    simp only [Prog.ViewQuiet] at hv
    simp only [Prog.ViewQuietTS]
    rcases hv with ⟨hd, hk⟩ | hl
    · exact .inl ⟨hd, ih hk⟩
    · exact .inr hl
  | bump _ ih => intro hv; simp only [Prog.ViewQuiet] at hv; simp only [Prog.ViewQuietTS]; exact ih hv
  | skip _ ih => intro hv; simp only [Prog.ViewQuiet] at hv; simp only [Prog.ViewQuietTS]; exact ih hv
  | peek _ ih => intro hv; simp only [Prog.ViewQuiet] at hv; simp only [Prog.ViewQuietTS]; exact fun v => ih v (hv v)
  | choose _ ih =>
    intro hv; simp only [Prog.ViewQuiet] at hv; simp only [Prog.ViewQuietTS]; exact fun v => ih v (hv v)
  | test _ _ iht ihe =>
    intro hv; simp only [Prog.ViewQuiet] at hv; simp only [Prog.ViewQuietTS]; exact ⟨iht hv.1, ihe hv.2⟩
  | call hk _ ih =>
    intro hv
    simp only [Prog.ViewQuiet] at hv
    simp only [Prog.ViewQuietTS]
    exact .inl ⟨fun s => not_term_of_kind hsys hus _ (hk s), fun v => ih v (hv v)⟩
  | raise => intro _; trivial

/-- **Combining**: the view census (`ViewQuiet R`) plus the terminal structure alone (`ViewQuietTS []`, where the
footprint side is vacuous) give census field 4. Used for the forms with `.sys`/`.userSys` calls. -/
public theorem vts_combine {R : List Loc} :
    ∀ {p : Prog}, p.ViewQuiet R → p.ViewQuietTS [] PartTakenTerm → p.ViewQuietTS R PartTakenTerm
  | .done, _, _ => trivial
  | .setRegs _ _ _ k, h, t => by
    simp only [Prog.ViewQuiet] at h
    simp only [Prog.ViewQuietTS] at t ⊢
    rcases h with ⟨hd, hk⟩ | hl
    · rcases t with ⟨-, tk⟩ | tl
      · exact .inl ⟨hd, vts_combine hk tk⟩
      · exact .inr tl
    · exact .inr hl
  | .bump _ k, h, t => by
    simp only [Prog.ViewQuiet] at h; simp only [Prog.ViewQuietTS] at t ⊢; exact vts_combine h t
  | .skip _ k, h, t => by
    simp only [Prog.ViewQuiet] at h; simp only [Prog.ViewQuietTS] at t ⊢; exact vts_combine h t
  | .peek _ k, h, t => by
    simp only [Prog.ViewQuiet] at h; simp only [Prog.ViewQuietTS] at t ⊢; exact fun v => vts_combine (h v) (t v)
  | .choose _ _ k, h, t => by
    simp only [Prog.ViewQuiet] at h; simp only [Prog.ViewQuietTS] at t ⊢; exact fun v => vts_combine (h v) (t v)
  | .test _ a b, h, t => by
    simp only [Prog.ViewQuiet] at h; simp only [Prog.ViewQuietTS] at t ⊢
    exact ⟨vts_combine h.1 t.1, vts_combine h.2 t.2⟩
  | .call _ k, h, t => by
    simp only [Prog.ViewQuiet] at h; simp only [Prog.ViewQuietTS] at t ⊢
    rcases t with ⟨hn, tk⟩ | ht
    · exact .inl ⟨hn, fun v => vts_combine (h v) (tk v)⟩
    · exact .inr ht
  | .raise _, _, _ => trivial

end IsaWitness.Std.Cycle.Proof.S3ViewTS
