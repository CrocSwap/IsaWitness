/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.L6WalkV3.Address
public import IsaWitness.ModelIface.Arch.Interface.S3Straddle
public import IsaWitness.ModelIface.Step.Fetch.Internal.Fetch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreProof

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Leak.FetchND.V3
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Mem IsaWitness.Std.Regime
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [hStore : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
  [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]

/-- Non-updating fetch events are bounded descriptor or instruction reads and markers. -/
def FetchRead : Event → Prop
  | .memRead a n _ k _ => a + n ≤ 2^64 ∧ (k = .AK_ifetch () ∨ k = .AK_ttw ())
  | .memWrite .. => False
  | _ => True

theorem walkRead {r : Translate.Result} {es : List Event}
    (types : ∀ e ∈ es, WalkEventShape e) (mem : memAccesses es = accessesOf r none)
    (bound : ∀ a ∈ r.reads, a + 8 ≤ 2^64) : ∀ e ∈ es, FetchRead e := by
  have member (a n : Nat) (w : Bool) (h : (w,a,n) ∈ memAccesses es) :
      w = false ∧ a ∈ r.reads ∧ n = 8 := by
    rw [mem] at h
    simp only [accessesOf,List.append_nil,List.mem_map,Prod.mk.injEq] at h
    obtain ⟨_,ha,rfl,rfl,rfl⟩ := h
    exact ⟨rfl,ha,rfl⟩
  intro e he
  rcases types e he with ⟨a,_,_,_,_,rfl⟩ | ⟨a,n,_,_,rfl⟩ | ⟨a,n,_,_,_,rfl⟩ |
    ⟨_,rfl⟩ | ⟨_,rfl⟩
  · have bad := (member a 4 false (List.mem_filterMap.mpr ⟨_,he,rfl⟩)).2.2
    cases bad
  · obtain ⟨_,ha,rfl⟩ := member a n false (List.mem_filterMap.mpr ⟨_,he,rfl⟩)
    exact ⟨bound _ ha,.inr rfl⟩
  · have bad := (member a n true (List.mem_filterMap.mpr ⟨_,he,rfl⟩)).1
    cases bad
  · trivial
  · trivial

def ReadLog (s t : State) : Prop :=
  ∃ es, t.events.toList = s.events.toList ++ es ∧ ∀ e ∈ es, FetchRead e

/-- The log contains an actual instruction payload as well as satisfying the read bounds. -/
def WordLog (s t : State) : Prop :=
  ∃ es, t.events.toList = s.events.toList ++ es ∧ (∀ e ∈ es, FetchRead e) ∧
    ∃ pa va, Event.memRead pa 4 (some va) (.AK_ifetch ()) false ∈ es

theorem ReadLog.beforeWord {s t u : State} (a : ReadLog s t) (b : WordLog t u) :
    WordLog s u := by
  obtain ⟨xs,hx,p⟩ := a
  obtain ⟨ys,hy,q,pa,va,h⟩ := b
  refine ⟨xs ++ ys,by rw [hy,hx,List.append_assoc],?_,pa,va,List.mem_append_right _ h⟩
  exact fun e he => (List.mem_append.mp he).elim (p e) (q e)

theorem ReadLog.eq {s t : State} (e : t.events = s.events) : ReadLog s t :=
  ⟨[],by rw [e,List.append_nil],by simp⟩

theorem translateReadLog {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (access : accessOf acc true = fetchAccess)
    (hreg : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1)
    (bound : ∀ a ∈ (translate c (memOf s) fetchAccess va).reads, a + 8 ≤ 2^64)
    {pa : Nat} (ok : okResult (translate c (memOf s) fetchAccess va) = some (pa,none))
    {d : AddressDescriptor} (run : AArch64_TranslateAddress va acc true 4 s = .ok d t) :
    ReadLog s t ∧ d.paddress.address.toNat = pa := by
  obtain ⟨_,facts⟩ := cfgAt_facts scope.cfg
  have noRME : featureAt s.regs .FEAT_RME = false := by
    have h := facts.rme
    unfold HaveRME runVal at h
    rw [IsaWitness.Std.feature_run] at h
    exact Option.some.inj h
  obtain ⟨_,types⟩ := translateAddress_walkEventShape va acc true 4 scope.el0 s t d
    facts.tlb noRME hreg hmde hhde run
  have eq := translateEquiv s va acc true 4 c scope
  simp only [run,access] at eq
  obtain ⟨alt,ha,agree,_,_,mem,preEv,_⟩ := eq
  obtain ⟨_,_,_,one⟩ := okResult_singleton _ _ _ ok
  rw [one,List.mem_singleton] at ha
  subst alt
  have app : t.events.toList = s.events.toList ++ t.events.toList.drop s.events.size :=
    by rw [← preEv]; exact (List.take_append_drop _ _).symm
  rw [eventDelta_of_append app] at types
  exact ⟨⟨_,app,walkRead types mem bound⟩,agree.2.2.1⟩

end IsaWitness.Std.Leak.FetchND.V3
