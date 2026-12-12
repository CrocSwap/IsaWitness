/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.Sve.DropFinal
public import IsaWitness.Std.Cycle.Proof.S3TerminalCallStrict
import all IsaWitness.Std.Cycle.Proof.S3TerminalCallStrict.Defs
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2

open Sail ArmFull
namespace IsaWitness.Std.Prog
set_option autoImplicit false

public theorem dropFinal_calls {p : Prog} {cs : List CallKind} (h : p.Calls cs) :
    p.dropFinal.Calls cs := by
  induction h with
  | done => exact .done
  | setRegs _ ih => rw [dropFinal]; split; exact .done; exact .setRegs ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose _ ih => exact .choose ih
  | test _ _ l r => exact .test l r
  | call hc _ ih => exact .call hc ih
  | raise => exact .raise

public theorem dropFinal_raises {p : Prog} {ks : List RaiseKind} (h : p.Raises ks) :
    p.dropFinal.Raises ks := by
  induction h with
  | done => exact .done
  | setRegs _ ih => rw [dropFinal]; split; exact .done; exact .setRegs ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose _ ih => exact .choose ih
  | test _ _ l r => exact .test l r
  | call _ ih => exact .call ih
  | raise h => exact .raise h

public theorem dropFinal_writes {p : Prog} {ws : List Loc} (h : p.Writes ws) :
    p.dropFinal.Writes ws := by
  induction h with
  | done => exact .done
  | setRegs hw _ ih => rw [dropFinal]; split; exact .done; exact .setRegs hw ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose _ ih => exact .choose ih
  | test _ _ l r => exact .test l r
  | call _ ih => exact .call ih
  | raise => exact .raise

private theorem late {p : Prog} (h : p.Late) : p.dropFinal.Late :=
  ⟨dropFinal_calls h.1, dropFinal_raises h.2⟩

public theorem dropFinal_view {p : Prog} {R : List Loc} {T : ∀ {α : Type}, Call α → Prop}
    (h : p.ViewQuietTS R T) : p.dropFinal.ViewQuietTS R T := by
  induction p with
  | done | raise => trivial
  | setRegs g fp fr k ih =>
    rw [dropFinal]
    split
    · trivial
    · exact Or.imp (fun h => ⟨h.1, ih h.2⟩) late h
  | bump _ _ ih | skip _ _ ih => exact ih h
  | peek _ _ ih | choose _ _ _ ih => exact fun v => ih v (h v)
  | test _ _ _ l r => exact ⟨l h.1,r h.2⟩
  | call c k ih =>
    rcases h with ⟨a,b⟩ | ⟨a,b⟩
    · exact .inl ⟨a, fun v => ih v (b v)⟩
    · exact .inr ⟨a, fun v => late (b v)⟩

public theorem dropFinal_draws {p : Prog} (h : p.DrawsSafe) : p.dropFinal.DrawsSafe := by
  induction p with
  | done | raise => trivial
  | setRegs g fp fr k ih => rw [dropFinal]; split; trivial; exact ih h
  | bump _ _ ih | skip _ _ ih => exact ih h
  | peek _ _ ih | call _ _ ih => exact fun v => ih v (h v)
  | choose _ _ _ ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
  | test _ _ _ l r => exact ⟨l h.1, r h.2⟩

public theorem dropFinal_args {p : Prog} {Q : ∀ {α : Type}, State → Call α → Prop} {G : Regs → Prop}
    (h : p.CallArgs Q G) : p.dropFinal.CallArgs Q G := by
  induction p generalizing G with
  | done | raise => trivial
  | setRegs g fp fr k ih => rw [dropFinal]; split; trivial; exact ih h
  | bump _ _ ih | skip _ _ ih => exact ih h
  | peek _ _ ih | choose _ _ _ ih => exact fun v => ih v (h v)
  | call _ _ ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
  | test _ _ _ l r => exact ⟨l h.1,r h.2⟩

end IsaWitness.Std.Prog
