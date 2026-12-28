/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.Cases

@[expose] public section
open IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.SvcOnly
namespace IsaWitness.Std
set_option autoImplicit false

inductive Prog.Direct (cs : List CallKind) : Prog → Prop where
  | done : Prog.Direct cs .done
  | setRegs {g fp k} : Prog.Direct cs k → Prog.Direct cs (.setRegs g fp k)
  | bump {site k} : Prog.Direct cs k → Prog.Direct cs (.bump site k)
  | skip {ks k} : Prog.Direct cs k → Prog.Direct cs (.skip ks k)
  | peek {α} {f : Regs → α} {k} : (∀ v, Prog.Direct cs (k v)) → Prog.Direct cs (.peek f k)
  | choose {α site} {u : Undef α} {k} : (∀ v, Prog.Direct cs (k v)) → Prog.Direct cs (.choose site u
      k)
  | test {c t e} : Prog.Direct cs t → Prog.Direct cs e → Prog.Direct cs (.test c t e)
  | call {α} {c : State → Call α} {k} : (∀ s, (c s).kind ∈ cs ∧ directArg s (c s)) → (∀ v, Prog.Direct cs (k v)) →
      Prog.Direct cs (.call c k)
  | raise {e} : Prog.Direct cs (.raise e)

theorem Prog.Direct.args {cs : List CallKind} {p : Prog} (h : p.Direct cs) :
    ∀ G, p.CallArgs @directArg G := by
  induction h with
  | done | raise => intro _; trivial
  | setRegs _ ih | bump _ ih | skip _ ih => intro _; exact ih _
  | peek _ ih | choose _ ih => intro _ v; exact ih v _
  | test _ _ ht he => intro _; exact ⟨ht _, he _⟩
  | call hc _ ih => intro _; exact ⟨fun s _ => (hc s).2, fun v => ih v _⟩

theorem Prog.Calls.direct_of_absent {cs : List CallKind} {p : Prog} (h : p.Calls cs)
    (absent : CallKind.takeException ∉ cs) : p.Direct cs := by
  induction h with
  | done => exact .done
  | raise => exact .raise
  | setRegs _ ih => exact .setRegs ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose _ ih => exact .choose ih
  | test _ _ ht he => exact .test ht he
  | @call α c _ hc _ ih =>
    refine .call (fun s => ⟨hc s, ?_⟩) ih
    have mem := hc s
    generalize c s = a at mem ⊢
    cases a with
    | exc e =>
      cases e with
      | takeException _ _ _ _ => exact False.elim (absent mem)
      | _ => trivial
    | _ => trivial

end IsaWitness.Std
