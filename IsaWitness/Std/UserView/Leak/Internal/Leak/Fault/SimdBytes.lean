/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.StoreLane
import IsaWitness.Std.Arch.Memory.Internal.StorePair
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.StoreLane
import all IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
import IsaWitness.Std.Arch.Fetch.FetchLocal
import IsaWitness.Std.Arch.Memory.Internal.StoreLocal
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem pair_aligned {t u : State} {c : Cfg} {a : AccessDescriptor} {x : BitVec 64}
    {v : BitVec (8 * 8)} {flag : Bool} (nf : (accessOf a flag).fetch = false)
    (p : PairPost t (translate c (memOf t) (accessOf a flag) x) c.ee 8 v u) :
    PairPost t (translate c (memOf t) (accessOf a true) x) c.ee 8 v u := by
  cases flag
  · have original := p
    obtain ⟨alt, ha, pa, attrs, ng, gp, ok, _⟩ := p
    rcases dataTranslation_cases c (memOf t) _ x nf with ⟨d, _, _, _, _, one, _⟩ | bad
    · rw [one, List.mem_singleton] at ha
      subst d
      have success : okResult (translate c (memOf t) (accessOf a false) x) = some (pa, alt.update) := by
        obtain ⟨out, upd⟩ := alt
        change out = _ at ok
        subst out
        unfold okResult
        rw [one]
      have eq := translate_aligned_irrel c (memOf t) (a.acctype == .AccessType_IFETCH) a.read a.write x _ true success
      unfold accessOf at *
      rw [eq]
      exact original
    · obtain ⟨_, _, fail⟩ := bad alt ha
      rw [fail] at ok
      cases ok
  · exact p

/-- Project a completed aligned chunk at its original EL0 data PAs. The input
memory may already contain the effects of earlier chunks. -/
private theorem pair_post_bytes {s e t : State} {va : BitVec 64} {c : Cfg} {acc : AccessDescriptor}
    {n : Nat} {v : BitVec (8 * n)} (inv : TakenInv s e) (cfg : cfgAt s va = some c)
    (store : StoreAcc acc) (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (aligned : va.toNat % n = 0) (low : va.toNat + n ≤ 2^55) (sep : DescDisjoint s)
    (inj : El0PAInjOn s (fun y => va.toNat ≤ y.toNat ∧ y.toNat < va.toNat + n))
    (post : PairPost e (translate c (memOf e) (accessOf acc true) va) c.ee n v t)
    {q : BitVec 64} (ql : q.toNat < 2^55) {p : Nat} (addr : el0ReadPA? s q = some p) :
    t.mem.get? p = if va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + n then
      some (v.extractLsb' (8 * (q.toNat - va.toNat)) 8) else e.mem.get? p := by
  obtain ⟨a, ha, pa, attrs, ng, gp, ok, _, mem, _⟩ := post
  have lane := prior_lane inv cfg store width aligned ha ok
  rw [mem]
  split
  · rename_i inside
    let i := q.toNat - va.toNat
    have hi : i < n := by unfold i; omega
    have eq : va + BitVec.ofNat 64 i = q := by
      apply BitVec.eq_of_toNat_eq
      rw [lane_toNat width va aligned i hi]
      unfold i
      omega
    have ptr := lane i hi
    rw [eq, addr] at ptr
    rw [Option.some.inj ptr, storeBytes_eq_range]
    exact inserted _ pa i (fun j => v.extractLsb' (8 * j) 8) n hi
  · rename_i outside
    have away : ∀ i < n, pa + i ≠ p := by
      intro i hi eq
      have h := lane i hi
      rw [eq] at h
      have small := lane_toNat width va aligned i hi
      have alias := inj _ (by dsimp only; rw [small]; omega) q p h addr
      rw [small, Nat.mod_eq_of_lt (show q.toNat < 2^56 by omega),
        Nat.mod_eq_of_lt (show va.toNat + i < 2^56 by omega)] at alias
      omega
    have untouched : OutsideLeafWrite a.update p := by
      intro u hu i hi
      obtain ⟨_, rd, _⟩ := ArchFacts.walkUpdateIsFlags _ _ _ _ a u ha hu
      have data : (accessOf acc true).fetch = false := by
        rcases store.gpr with h | h <;> unfold accessOf <;> rw [h] <;> rfl
      rw [(takenInv_translate inv cfg _).1, reads_acc_irrel c (memOf s) _ readAccess va data] at rd
      exact Ne.symm (sep q va c p cfg addr u.addr rd i hi)
    exact (storeBytes_getElem?_out _ pa v p away).trans (applyUpdate_get?_outside _ _ _ p untouched)

private theorem pair_inv {sX e e' : State} (hB : DataMemoryBacked sX) (hI : TakenInv sX e)
    {va : BitVec 64} {c : Translate.Cfg} {acc : Translate.Access} (hcfg : Translate.cfgAt sX va = some c)
    (hf : acc.fetch = false) (hw : acc.write = true) {n : Nat} {v : BitVec (8 * n)}
    (hpage : ∀ alt ∈ (Translate.translate c (Translate.memOf e) acc va).alts, ∀ pa attrs nG gp,
      alt.outcome = .ok pa attrs nG gp → ∀ i < n, (pa + i) / 4096 = pa / 4096)
    (hpost : Mem.Store.PairPost e (Translate.translate c (Translate.memOf e) acc va) c.ee n v e')
    (htags : e'.tags = e.tags) :
    TakenInv sX e' := by
  obtain ⟨alt, halt, pa, attrs, nG, gp, hok, -, hmem, -⟩ := hpost
  let mid : State := { e with mem := Translate.applyUpdate c.ee e.mem alt.update }
  have hmid : TakenInv sX mid := by
    cases hu : alt.update with
    | none => exact takenInv_congr (e := e) (by simp [mid, hu, Translate.applyUpdate]) rfl hI
    | some u =>
      exact takenInv_update_at hI hcfg halt hu rfl (by simp [mid, hu])
  obtain ⟨alt0, h0, ho0⟩ := (takenInv_translate hI hcfg acc).2 alt halt pa attrs nG gp hok
  exact takenInv_store hB hmid hcfg hf hw h0 ho0 v (hpage alt halt pa attrs nG gp hok) htags hmem

end IsaWitness.Std.Leak
