/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchWord
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Det
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Facts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Wf
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Det
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Draws
public import IsaWitness.ModelIface.Step.Supply.Arch.Translate.Internal.Draws
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Facts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.WpDet
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.UserOnly.Primitives
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.UserOnly.Contracts
public import IsaWitness.ModelIface.Core.Interface.S1

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail ArmFull
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Kit.Closure.UserOnly

namespace IsaWitness.Std.UserView
set_option autoImplicit false

/-- Once an IFETCH translation is successful and Normal, it is the unique
allowed alternative. Device fetches and fault-time AF choice are handled separately. -/
theorem fetchOk_unique_of_normal (c : Cfg) (mem : PhysMem) (va : BitVec 64)
    {alt : Alt} {pa : Nat} {attrs : Attrs} {nG gp : Bool}
    (member : alt ∈ (translate c mem fetchAccess va).alts)
    (outcome : alt.outcome = .ok pa attrs nG gp) (normal : attrs.device = false) :
    okResult (translate c mem fetchAccess va) = some (pa, alt.update) := by
  rcases translate_cases c mem fetchAccess va with early | ⟨entered, r, k, l, walk⟩ |
    ⟨entered, r, level, address, desc, tables, walk⟩
  · simp only [translate_noleaf c mem fetchAccess va early, List.mem_singleton] at member
    rw [member] at outcome
    cases outcome
  · simp only [translate_walkErr c mem fetchAccess va entered walk, List.mem_singleton] at member
    rw [member] at outcome
    cases outcome
  · obtain ⟨al, pf, idv, afw, dbw, align, _, dev, _, dirty, shape⟩ :=
      translate_ok_shape c mem fetchAccess va entered walk
    have alignFalse : al = false := by simpa [fetchAccess] using align
    have dirtyFalse : dbw = false := by simpa only [fetchAccess, Bool.and_false] using dirty
    have layout := shape
    rw [alignFalse, dirtyFalse] at layout
    simp only [Bool.false_eq_true, ite_false] at layout
    cases device : idv with
    | true =>
      rw [layout] at member
      simp only [device, ite_true, List.mem_append, List.mem_singleton] at member
      rcases member with faulty | allowed
      · rw [fAlts_outcome faulty] at outcome
        cases outcome
      · rw [allowed] at outcome
        have memoryType := (Outcome.ok.inj outcome).2.1
        have requiresDevice : (c.attrs fetchAccess desc.toNat).device = true := by
          have both : ((c.attrs fetchAccess desc.toNat).device && (c.el0Perms tables desc.toNat).x)
              = true :=
            by
            simpa only [fetchAccess, Bool.true_and, device] using dev.symm
          exact (Bool.and_eq_true_iff.mp both).1
        have bad : attrs.device = true := memoryType ▸ requiresDevice
        rw [normal] at bad
        cases bad
    | false =>
      cases permit : pf with
      | true =>
        rw [layout] at member
        simp only [device, Bool.false_eq_true, ite_false, permit, ite_true] at member
        rw [fAlts_outcome member] at outcome
        cases outcome
      | false =>
        have selected : (translate c mem fetchAccess va).alts = [alt] := by
          rw [layout] at member ⊢
          simp only [device, permit, Bool.false_eq_true, ite_false, List.mem_singleton] at member
          simp only [device, permit, Bool.false_eq_true, ite_false, ← member]
        unfold okResult
        rw [selected]
        cases alt with
        | mk result update =>
          change result = .ok pa attrs nG gp at outcome
          subst result
          rfl

/-- Backing all four payload bytes after the selected leaf update makes the
instruction word available, using the actual adjacent VA lanes. -/
theorem fetchWord_of_readBacked (s : State) (va : BitVec 64) (c : Cfg) (pa : Nat)
    (u : Option LeafUpdate) (config : cfgAt s va = some c) (aligned : va.toNat % 4 = 0)
    (translated : okResult (translate c (memOf s) fetchAccess va) = some (pa, u))
    (nondDevice : ∀ i, i < 4 → isMMIO (pa + i) = false)
    (backed : ReadBacked 4 pa {s with mem := applyUpdate c.ee s.mem u}) :
    ∃ word, fetchWord? s va = some word := by
  have lane (i : Nat) (hi : i < 4) : ∃ b, el0FetchByte? s (va + BitVec.ofNat 64 i) = some b := by
    obtain ⟨cfg, address⟩ := fetchWord_translateLane s va c config aligned pa u translated i hi
    obtain ⟨b, byte⟩ := backed i hi
    change (applyUpdate c.ee s.mem u)[pa + i]? = some b at byte
    exact ⟨b, by simpa [el0FetchByte?, cfg, address, need, nondDevice i hi] using byte⟩
  obtain ⟨b0, zero⟩ := lane 0 (by decide)
  obtain ⟨b1, one⟩ := lane 1 (by decide)
  obtain ⟨b2, two⟩ := lane 2 (by decide)
  obtain ⟨b3, three⟩ := lane 3 (by decide)
  have h0 : el0FetchByte? s va = some b0 := by simpa using zero
  have h1 : el0FetchByte? s (va + 1) = some b1 := one
  have h2 : el0FetchByte? s (va + 2) = some b2 := two
  have h3 : el0FetchByte? s (va + 3) = some b3 := three
  unfold fetchWord?
  rw [h0, h1, h2, h3]
  exact ⟨_, rfl⟩

end IsaWitness.Std.UserView
end
