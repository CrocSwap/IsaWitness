/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFetchFacts
public import IsaWitness.Chip.GB10.SveRegistryFetchReady
public import IsaWitness.Std.Cycle.RegistryV2.Sve.RegisteredWord
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public import IsaWitness.Chip.GB10.SveFetchQuery
import all IsaWitness.Chip.GB10.SveFetchFacts
import all IsaWitness.Std.Cycle.Proof.S3Fetch
import all IsaWitness.Std.Cycle.Proof.S3PartStmts
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.PilotAddImm
import all IsaWitness.Std.Cycle.Proof.S4Fetch
import all IsaWitness.Std.Cycle.OutcomeDefs
import IsaWitness.Std.Arch.Translate.Internal.PropsWalk
import all IsaWitness.Std.Arch.Fetch.FetchControl

namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView
open IsaWitness.Std.Translate
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

private theorem fetch_physical {s sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn w)
    : fetchWord? s s.regs._PC = some w ∧
    (∃ pa u, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,u) ∧
      pa + 4 < 2 ^ 56 ∧ (∀ i < 4, isMMIO (pa + i) = false) ∧
      (∀ i < 4, ((applyUpdate c.ee s.mem u).get? (pa + i)).isSome) ∧
      w = readWordLE (applyUpdate c.ee s.mem u) pa) := by
  obtain ⟨s4,rf,fetch,_⟩ := reach
  obtain ⟨casesF,_⟩ := sve_fetch_cases s c acc H H.hnoReset H.noResidual H.hnoIllegal
    H.syncCfg H.nonSecure s4 drawn rf
  rcases casesF with ⟨alt,hmem,pa,a,g,p,_,_,ok,run4,run0,_⟩ | ⟨_,_,_,err,_⟩
  · have word : w = readWordLE (applyUpdate c.ee s.mem alt.update) pa :=
      congrArg Prod.snd (EStateM.Result.ok.inj (fetch.symm.trans run4)).1
    have aligned : s.regs._PC.toNat % 4 = 0 := by
      apply Classical.byContradiction
      intro mis
      obtain ⟨_,_,_,_,bad,_⟩ := s4_fetchInstr_pcAlignment s H.ready mis H.syncCfg
      rw [run0] at bad
      cases bad
    cases H.tr with
    | fault k l _ _ allFault =>
      have bad := allFault alt hmem
      rw [ok] at bad
      cases bad
    | mapped scope mem allOk =>
      obtain ⟨_,_,_,_,ok',nd,bound,backed⟩ := allOk alt hmem
      rw [ok] at ok'
      cases ok'
      have len := Translate.singleAlt c (memOf s) (accessOf acc true) s.regs._PC H.noResidual
      have single : (translate c (memOf s) (accessOf acc true) s.regs._PC).alts = [alt] := by
        generalize (translate c (memOf s) (accessOf acc true) s.regs._PC).alts = xs at len hmem ⊢
        cases xs with
        | nil => cases hmem
        | cons x xs =>
          cases xs with
          | nil => rw [List.mem_singleton.mp hmem]
          | cons => simp at len
      obtain ⟨a',_,_,ha,_,hfa,_,_⟩ := ifetchAcc_run H.hacc
      have translated : okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,alt.update) := by
        rw [← ha] at single
        rw [← hfa]
        unfold okResult
        rw [single]
        cases alt with
        | mk o u =>
          simp only at ok
          subst o
          rfl
      have fw := fetchWord_readWordLE s _ c pa alt.update scope.cfg aligned translated nd backed
      exact ⟨fw.trans (congrArg some word.symm),⟨pa,alt.update,translated,bound,nd,backed,word⟩⟩
  · rw [fetch] at err
    cases err

/-- The same four backed bytes determine the EL0 word at the initial PC
and the registry result at actual execution entry. The byte addresses use
the memory after any translation update. -/
public theorem sve_fetch_bytes {s sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn w)
    (q : Query) (eq : q.word = w) :
    fetchWord? s s.regs._PC = some w ∧
    (∃ pa u, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,u) ∧
      pa + 4 < 2 ^ 56 ∧ (∀ i < 4, isMMIO (pa + i) = false) ∧
      (∀ i < 4, ((applyUpdate c.ee s.mem u).get? (pa + i)).isSome) ∧
      w = readWordLE (applyUpdate c.ee s.mem u) pa) ∧
    ∃ k, (decoder Empty).select q = some k ∧
      (∀ q' : Query, q'.word = w → (decoder Empty).select q' = some k) ∧
      ∃ e, lookup inventory k = some e ∧ WordResult e w sX := by
  obtain ⟨view,bytes⟩ := fetch_physical H reach
  obtain ⟨row,hrow,active⟩ := q.admitted
  obtain ⟨_,_,_,_,stable⟩ := sve_fetch_query w row hrow (eq ▸ active.2)
  have ready : ∀ p ∈ patterns, p.active q.word q.floor → Ready p.descriptor sX := by
    intro p hp _
    have bounds : 0 ≤ p.descriptor.seeIndex ∧ p.descriptor.seeFloor = none := by
      simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    exact sve_fetch_ready p.descriptor bounds.1 bounds.2 H reach
  obtain ⟨k,sel,e,hit,result,_⟩ := run_registered q ready
  rw [eq] at result
  exact ⟨view,bytes,k,sel,fun q' h => (stable q' h).trans ((stable q eq).symm.trans sel),e,hit,result⟩

end IsaWitness.Chip.GB10
