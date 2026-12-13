/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.FetchND.Defs
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopAddr
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Det
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Facts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.TopFull
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsUpd
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Wf
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Det
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Draws
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Endian
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Facts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Pre
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.S1Top
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Tail
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFrame
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFull
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.WpDet
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.RL
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.WKeep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleWalkTranslate
public import IsaWitness.ModelIface.Step.Shims

/-!
# The fetch translation appends no explicit-data event (A49(b), decision 277)

Under `Translate.InScope` (the fetch's `FetchTranslationOutcome` carries it) the translation
    equivalence
(`translateEquiv`) says `AArch64_TranslateAddress` succeeds and its memory accesses are exactly the
    spec's:
the descriptor reads, then the leaf update at the leaf descriptor's address
    (itself a descriptor read,
`translate_update_mem`). `InScope.descMem` puts every descriptor read outside the GIC page, so the
walk
lemma `translateAddress_nonGicNonExplicit` (every walk event is a GIC read or non-explicit) leaves
    an empty
explicit-data trace.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Leak.FetchND
set_option autoImplicit false
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

public section

/-- The leaf a walk reaches is among the descriptor addresses it read. -/
theorem walkFrom_leaf_mem (c : Cfg) (m : PhysMem) (va : BitVec 64) :
    ∀ (fuel level base : Nat) (t : TablePerms) (l a : Nat) (d : BitVec 64) (t' : TablePerms),
      (c.walkFrom m va fuel level base t).2 = .ok (l, a, d, t') → a ∈
          (c.walkFrom m va fuel level base t).1
  | 0, _, _, _, _, _, _, _, h => by simp [Cfg.walkFrom] at h
  | fuel + 1, level, base, t, l, a, d, t', h => by
    unfold Cfg.walkFrom at h ⊢
    simp only at h ⊢
    generalize c.descAddr level base va = A at h ⊢
    generalize readDesc m c.ee A = D at h ⊢
    by_cases c1 : c.oaOutOfRange A = true
    · simp only [c1, ite_true, reduceCtorEq] at h
    simp only [c1, Bool.false_eq_true, ite_false] at h ⊢
    by_cases c2 : (!D.toNat.testBit 0) = true
    · simp only [c2, ite_true, reduceCtorEq] at h
    simp only [c2, Bool.false_eq_true, ite_false] at h ⊢
    by_cases c3 : (D.toNat.testBit 1 && level != 3) = true
    · simp only [c3, ite_true] at h ⊢
      exact List.mem_cons_of_mem _ (walkFrom_leaf_mem c m va fuel _ _ _ l a d t' h)
    simp only [c3, Bool.false_eq_true, ite_false] at h ⊢
    have ha : A = a := by
      revert h
      repeat' split
      all_goals (try intro h)
      all_goals first | (cases h; rfl) | cases h
    rw [← ha]
    exact List.mem_cons_self

theorem leafUpdate_addr {a : Nat} {d : BitVec 64} {af db : Bool} {u : LeafUpdate}
    (h : leafUpdate a d af db = some u) : u.addr = a := by
  revert h
  unfold leafUpdate
  dsimp only
  repeat' split
  all_goals intro h
  all_goals first | (cases h; rfl) | cases h

/-- A translation's leaf update is at one of the descriptor addresses it read. -/
theorem translate_update_mem (c : Cfg) (m : PhysMem) (acc : Access) (va : BitVec 64) {alt : Alt}
    (halt : alt ∈ (translate c m acc va).alts) {u : LeafUpdate} (hu : alt.update = some u) :
    u.addr ∈ (translate c m acc va).reads := by
  revert halt
  unfold translate
  split
  · intro halt; simp only [List.mem_singleton] at halt; subst halt; simp at hu
  · rcases hw : c.walkFrom m va 4 c.startLevel c.tableBase0 {} with ⟨reads, w⟩
    cases w with
    | error e =>
      obtain ⟨k, l⟩ := e
      simp only [hw]
      intro halt; simp only [List.mem_singleton] at halt; subst halt; simp at hu
    | ok lf =>
      obtain ⟨level, a, d, t⟩ := lf
      have ha : a ∈ reads := by
        have := walkFrom_leaf_mem c m va 4 c.startLevel c.tableBase0 {} level a d t (by rw [hw])
        rwa [hw] at this
      simp only [hw]
      intro halt
      have key : ∃ af db, alt.update = leafUpdate a d af db := by
        revert halt
        repeat' split
        all_goals
          intro halt
          simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_singleton,
                     List.mem_cons,
            List.not_mem_nil, or_false] at halt
        all_goals first
          | (obtain ⟨af, -, db, -, rfl⟩ := halt; exact ⟨af, db, rfl⟩; done)
          | (subst halt; exact ⟨_, _, rfl⟩; done)
          | (rcases halt with ⟨af, -, db, -, h1⟩ | h1 <;> (subst h1; exact ⟨_, _, rfl⟩))
      obtain ⟨af, db, hup⟩ := key
      rw [hup] at hu
      rw [leafUpdate_addr hu]
      exact ha

private theorem mem_memAccesses {L : List Event} {pa n : Nat} {va : Option Nat}
    {k : Access_kind arm_acc_type} {tag : Bool} (h : Event.memRead pa n va k tag ∈ L) :
    (false, pa, n) ∈ memAccesses L := by
  unfold memAccesses
  exact List.mem_filterMap.2 ⟨_, h, rfl⟩

/-- Every memory access of `accessesOf r u` (for an alternative of `r`) is at one of `r`'s reads. -/
private theorem accessesOf_mem {c : Cfg} {m : PhysMem} {acc : Access} {va : BitVec 64} {alt : Alt}
    (halt : alt ∈ (translate c m acc va).alts) {w : Bool} {pa n : Nat}
    (h : (w, pa, n) ∈ accessesOf (translate c m acc va) alt.update) :
    pa ∈ (translate c m acc va).reads := by
  unfold accessesOf at h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨a, ha, he⟩ := List.mem_map.1 h
    simp only [Prod.mk.injEq] at he
    rw [← he.2.1]; exact ha
  · cases hu : alt.update with
    | none => rw [hu] at h; cases h
    | some u =>
      rw [hu] at h
      have hm := translate_update_mem c m acc va halt hu
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      rcases h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> exact hm

/-- The EL0 instruction-fetch translation (`aligned = true`) succeeds and appends events with an
    empty
explicit-data trace, under the translation scope and the release walk controls. -/
theorem translateAddress_noData {st : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (size : Int) (scope : InScope st va acc c)
    (hreg : runVal (TranslationRegime EL0) st = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get st.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get st.regs) = 0#1) :
    ∃ d u, AArch64_TranslateAddress va acc true size st = .ok d u ∧
      ∃ δ, u.events.toList = st.events.toList ++ δ ∧ dataVATraceV2 δ = [] := by
  obtain ⟨_, facts⟩ := cfgAt_facts scope.cfg
  have noRME : featureAt st.regs .FEAT_RME = false := by
    have h := facts.rme
    unfold HaveRME runVal at h
    rw [IsaWitness.Std.feature_run] at h
    exact Option.some.inj h
  have E := translateEquiv st va acc true size c scope
  cases hrun : AArch64_TranslateAddress va acc true size st with
  | error e s' => rw [hrun] at E; exact E.elim
  | ok d u =>
    rw [hrun] at E
    obtain ⟨alt, halt, -, -, -, hacc, htake, -⟩ := E
    obtain ⟨-, hng⟩ := translateAddress_nonGicNonExplicit va acc true size scope.el0 st u d
      facts.tlb noRME hreg hmde hhde hrun
    let δ := u.events.toList.drop st.events.size
    have hδ : u.events.toList = st.events.toList ++ δ := by
      rw [← htake]; exact (List.take_append_drop _ _).symm
    have hdrop : u.events.toList.drop st.events.size = δ := rfl
    have hdel : eventDelta st u = δ := eventDelta_of_append hδ
    rw [hdel] at hng
    refine ⟨d, u, rfl, δ, hδ, ?_⟩
    refine (nonGicNonExplicit_to_dataVATraceV2_nil hng ?_).2.2
    intro e he pa n v k tag hev
    subst hev
    have hm : (false, pa, n) ∈ accessesOf (translate c (memOf st) (accessOf acc true) va) alt.update
        :=
      by
      rw [← hacc, hdrop]; exact mem_memAccesses he
    have hr := accessesOf_mem halt hm
    have := (scope.descMem pa hr 0 (by decide)).2.1
    simpa using this

end

end IsaWitness.Std.Leak.FetchND
