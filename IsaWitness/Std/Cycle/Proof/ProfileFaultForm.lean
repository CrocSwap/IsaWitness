/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.ProfileOrderDefs
public import IsaWitness.Std.Cycle.Proof.BranchFaultArg
public import IsaWitness.Std.Kit.LoadStore.Ordered
public import IsaWitness.Std.Arch.Debug.Internal.Off.LoadStore
import all IsaWitness.Std.Cycle.Proof.ErrorQuiet
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Base.Inventory.Defs
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import all IsaWitness.Std.Kit.LoadStore.Single.Defs
import all IsaWitness.Std.Kit.LoadStore.Ordered.Defs
import all IsaWitness.Std.Kit.EodCases.Defs
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
import all IsaWitness.Std.Base.Schema.Defs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Std.LdstKit
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

theorem CheckedProfile.nil : CheckedProfile [] := fun _ h => nomatch h

-- CORE: the inventory selects one witness, including its dependent field type.
theorem CheckedProfile.cons {f : Form} (w : FormWitness f) {fs : List Form}
    (eq : fullInventory f = some w) (h : ProfileFaultForm w) (rest : CheckedProfile fs) :
    CheckedProfile (f :: fs) := by
  intro g hg v hv
  rcases List.mem_cons.mp hg with rfl | tail
  · obtain rfl := Option.some.inj (eq.symm.trans hv)
    exact h
  · exact rest _ tail _ hv

theorem CheckedProfile.append {fs gs : List Form} (a : CheckedProfile fs) (b : CheckedProfile gs) :
    CheckedProfile (fs ++ gs) :=
  fun f h => (List.mem_append.mp h).elim (a f) (b f)

-- CORE: specialize the ordering evidence before using the original decode
-- context. The form may be the target of a SEE retry.
theorem ProfileFaultForm.at_case {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {real : Type} [SailReal real] [SailReal.Laws real]
    {sF x r : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields} (h : ProfileFaultForm d.witness)
    (H : S3Hyp inv s c acc) (reach : ReachExec s sF x drawn w) (form : ExecForm real inv w x r d cs) :
    FaultCase real x r d cs := by
  have calls := d.witness.effects.calls_ok cs form.1 real d.fields
  exact ⟨(formGapCtx H reach form).2, faultArg_of_calls h.2.1 calls _, h.2.2 cs form.1 real d.fields,
    censusErrorCalls_nonDirect d H reach h.1⟩

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}

theorem ProfileFaultForm.exit (H : S3Hyp inv s c acc)
    {sF sX r : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (reach : ReachExec s sF sX drawn w) (form : ExecForm real inv w sX r d cs)
    (args : (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True))
    (h : ProfileFaultForm d.witness) : FormExitFP (cs.prog real d.fields) sX r := by
  exact (exactFormExit_of_case H.toS3HypBase reach form args (.inr (h.at_case H reach form))).fp

namespace ProfileOrder

theorem speReturns (ar ex at' : BitVec 1) (load : Bool) : (speExtendedTail ar ex at' load).Returns := by
  intro s
  rw [← speExtendedTail_run]
  obtain ⟨t, hr, _⟩ := Debug.Off.loadStore_quiet s ar ex at' load
  simp only [Bind.bind, EStateM.bind, PreSail.readReg_apply]
  split
  · exact ⟨t, hr⟩
  · exact ⟨s, rfl⟩

theorem done : ProfileOrder .done := trivial
theorem fail {e : State → exception} : ProfileOrder (.raise e) := trivial
theorem bump {site : Nat} {p : Prog} (h : ProfileOrder p) : ProfileOrder (.bump site p) := h
theorem skip {sites : Regs → List Nat} {p : Prog} (h : ProfileOrder p) : ProfileOrder (.skip sites p) := h
theorem peek {α : Type} {f : Regs → α} {k : α → Prog} (h : ∀ a, ProfileOrder (k a)) :
    ProfileOrder (.peek f k) := fun a => h a
theorem choice {α : Type} {site : Nat} {u : Undef α} {k : α → Prog} (h : ∀ a, ProfileOrder (k a)) :
    ProfileOrder (.choose site u k) := fun a => h a
theorem test {c : State → Bool} {a b : Prog} (ha : ProfileOrder a) (hb : ProfileOrder b) :
    ProfileOrder (.test c a b) := And.intro ha hb
theorem call {α : Type} {c : State → Call α} {k : α → Prog}
    (nt : ∀ s, ¬ PartTakenTerm (c s)) (h : ∀ a, ProfileOrder (k a)) :
    ProfileOrder (.call c k) := Or.inl ⟨nt, h⟩
theorem write {g fp fr} {k : Prog} (h : k.Returns) :
    ProfileOrder (.setRegs g fp fr k) := Or.inr h

theorem base (rn : BitVec 5) {k : BitVec 64 → Prog} (h : ∀ a, ProfileOrder (k a)) :
    ProfileOrder (baseProg rn k) := by
  unfold baseProg
  split
  · exact bump (skip (test (call (fun _ h => h) (fun _ => peek h)) (peek h)))
  · exact peek h

theorem decode {p : Prog} (see : Int) (ks : List Nat) (h : ProfileOrder p) :
    ProfileOrder (BtiStep.decodePrefix see ks p) := by
  have hks : ProfileOrder (BtiStep.bumps ks p) := by
    induction ks with
    | nil => exact h
    | cons _ _ ih => exact bump ih
  exact Or.inl ⟨see_disjoint_projection, hks⟩

theorem eod (b : Bool) {p : Prog} (h : ProfileOrder p) : ProfileOrder (EodCases.eodW b p) := by
  cases b
  · exact h
  · exact test (call (fun _ h => h) fun _ => h) h

theorem eodCases {F : Type} (D : Bool → F → Prog) (see : Int) (ks : List Nat)
    (h : ∀ b v, ProfileOrder (D b v)) : ∀ cs ∈ EodCases.cases D see ks,
      ∀ (real : Type) [SailReal real] v, ProfileOrder (cs.prog real v) := by
  intro cs hc R _ v
  simp only [EodCases.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact decode see ks (h false v)
  · exact decode see ks (h true v)


theorem cases {F : Type} (E : BtiStep.ExecSpec F) (see : Int) (ks : List Nat)
    (h : ∀ v, ProfileOrder (E.prog v)) : ∀ cs ∈ BtiStep.cases E see ks,
      ∀ (real : Type) [SailReal real] v, ProfileOrder (cs.prog real v) := by
  intro cs hc R _ v
  simp only [BtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact decode see ks (h v)
  · exact decode see ks (test (call (fun _ h => h) fun _ => h v) (h v))

end ProfileOrder
end
end IsaWitness.Std.Cycle.Proof
