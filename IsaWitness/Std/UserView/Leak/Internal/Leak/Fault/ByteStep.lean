/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.ByteProgress
import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.StoreBytes
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatWrite
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem alignedPost {t u : State} {c : Cfg} {a : AccessDescriptor} {x : BitVec 64}
    {v : BitVec (8 * 1)} {flag : Bool} (nf : (accessOf a flag).fetch = false)
    (p : StorePost t (translate c (memOf t) (accessOf a flag) x) c.ee 1 v u) :
    StorePost t (translate c (memOf t) (accessOf a true) x) c.ee 1 v u := by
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

private theorem extend_one (base atLane q i : Nat) (nat : atLane = base + i)
    (byte : Nat → BitVec 8) (full : Nat → BitVec 8) (eq : byte 0 = full (8 * i))
    (old : Option (BitVec 8)) :
    (if atLane ≤ q ∧ q < atLane + 1 then some (byte (8 * (q - atLane)))
      else if true = true ∧ base ≤ q ∧ q < base + i then some (full (8 * (q-base))) else old) =
      if true = true ∧ base ≤ q ∧ q < base + (i+1) then some (full (8 * (q-base))) else old := by
  subst atLane
  simp only [true_and]
  split
  · rw [ite_eq_left (by omega : base ≤ q ∧ q < base + (i+1)),
      show q - (base + i) = 0 by omega, show q - base = i by omega]
    exact congrArg some eq
  · split <;> split <;> first | rfl | omega

private theorem write_step {s t u : State} {va : BitVec 64} {n i : Nat} {v : BitVec (n*8)}
    (h : progress s va true v i t) (back : DataMemoryBacked s)
    (sep : DescDisjoint s) (low : va.toNat + n ≤ 2^55)
    (inj : El0PAInjOn s (fun y => va.toNat ≤ y.toNat ∧ y.toNat < va.toNat + n))
    (hi : i < n) {c : Cfg} {a : AccessDescriptor}
    (cfg : cfgAt s (va + BitVec.ofNat 64 i) = some c) (store : StoreAcc a)
    {flag : Bool} {value : BitVec 8} (bytes : value.extractLsb' 0 8 = v.extractLsb' (8 * i) 8)
    (post : StorePost t (translate c (memOf t) (accessOf a flag) (va + BitVec.ofNat 64 i)) c.ee 1 value u)
    (p : EventsPrefix t u) (tr : dataVATraceV2 (eventDelta t u) = [(some (va + BitVec.ofNat 64 i).toNat, 1, true)]) :
    progress s va true v (i+1) u := by
  have nf : (accessOf a flag).fetch = false := by
    rcases store.gpr with g | g <;> unfold accessOf <;> rw [g] <;> rfl
  have inv := takenInv_storePost back h.1 cfg nf (show (accessOf a flag).write = true from store.write)
    (by intro _ _ _ _ _ _ _ j hj; rw [show j = 0 by omega]; rfl) post
    (by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ht⟩ := post; exact ht)
  refine ⟨inv, h.2.1.trans p, log_step h p tr, ?_⟩
  intro q ql pa addr
  have nat := FlatWrite.toNat_add_small va i (by omega)
  have unique : El0PAInjOn s (fun y => (va + BitVec.ofNat 64 i).toNat ≤ y.toNat ∧
      y.toNat < (va + BitVec.ofNat 64 i).toNat + 1) := by
    intro y hy
    rw [nat] at hy
    exact inj y ⟨by omega, by omega⟩
  have res := store_post_bytes h.1 cfg store (.inl rfl) (Nat.mod_one _) (by rw [nat]; omega)
    sep unique (alignedPost nf post) ql addr
  rw [res, h.2.2.2 q ql pa addr]
  exact extend_one va.toNat _ q.toNat i nat (fun j => value.extractLsb' j 8)
    (fun j => v.extractLsb' j 8) bytes _
end IsaWitness.Std.Leak
