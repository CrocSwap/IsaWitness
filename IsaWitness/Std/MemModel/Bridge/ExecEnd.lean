/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.ExecVal
public section
/-!
# B3: the end memory of a bridge trace is the replay of its log

`coMax_exists`, `coMax_val`: per byte, the `co`-maximal write of `toExec bs m0` exists, and every
`co`-maximal write holds `bReplay m0 bs` (the last write to the byte in log order, else the initial
value). `bReplay_bytesOfLog`: for a covered, in-range log, replaying the byte writes of
`bytesOfLog` is replaying the log's writes (`replayWrites`). Together: a Sail cycle's generic end
memory (its `co`-last write per byte) is the memory after replaying its log (used by
`Release.Export.MemModelRun.endMemG_toIface`, reviewer-2 A1 MED-1/2).
-/

namespace IsaWitness.Std.MemModel.Bridge.Thread
set_option autoImplicit false
open IsaWitness.Std.MemModel

variable {bs : List BAcc}

theorem lastW_none_spec (a : Addr) : ∀ n, lastW bs a n = none →
    ∀ k : Fin bs.length, k.val < n → ¬ (bs[k].isWrite = true ∧ bs[k].addr = a)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
    simp only [lastW] at h
    split at h
    · rename_i hn
      split at h
      · cases h
      · rename_i hc
        by_cases e : k.val = n
        · have : k = ⟨n, hn⟩ := Fin.ext e
          subst this; exact hc
        · exact lastW_none_spec a n h k (by omega)
    · exact lastW_none_spec a n h k (by have := k.isLt; omega)

theorem lastW_max (a : Addr) : ∀ n (j : Fin bs.length), lastW bs a n = some j →
    ∀ k : Fin bs.length, j < k → k.val < n → ¬ (bs[k].isWrite = true ∧ bs[k].addr = a)
  | 0, _, h, _, _, _ => by simp [lastW] at h
  | n + 1, j, h, k, hjk, hk => by
    simp only [lastW] at h
    split at h
    · rename_i hn
      split at h
      · cases h; exact absurd hjk (by simp [Fin.lt_def]; omega)
      · rename_i hc
        by_cases e : k.val = n
        · have : k = ⟨n, hn⟩ := Fin.ext e
          subst this; exact hc
        · exact lastW_max a n j h k hjk (by omega)
    · exact lastW_max a n j h k hjk (by have := k.isLt; omega)

theorem coMax_exists (a : Addr) :
    ∃ w : BEv bs, isWr w = true ∧ locOf w = a ∧ ∀ w' : BEv bs, ¬ coB w w' := by
  cases hl : lastW bs a bs.length with
  | none =>
    refine ⟨.inr a, rfl, rfl, fun w' hc => ?_⟩
    cases w' with
    | inr b => simp [coB] at hc
    | inl k =>
      obtain ⟨_, hw, hloc, _⟩ := hc
      exact lastW_none_spec a _ hl k k.isLt ⟨hw, hloc.symm⟩
  | some j =>
    obtain ⟨_, hw, ha⟩ := lastW_spec bs hl
    refine ⟨.inl j, hw, ha, fun w' hc => ?_⟩
    cases w' with
    | inr b => simp [coB] at hc
    | inl k =>
      obtain ⟨_, hkw, hloc, hjk⟩ := hc
      exact lastW_max a _ j hl k hjk k.isLt ⟨hkw, hloc.symm.trans ha⟩

theorem coMax_val (m0 : Addr → BitVec 8) (a : Addr) (w : BEv bs) (hw : isWr w = true)
    (hl : locOf w = a) (hmax : ∀ w' : BEv bs, ¬ coB w w') : wVal m0 w = bReplay m0 bs a := by
  have hb := bReplay_take (bs := bs) m0 a bs.length (Nat.le_refl _)
  rw [List.take_of_length_le (Nat.le_refl _)] at hb
  rw [hb]
  cases hlw : lastW bs a bs.length with
  | none =>
    cases w with
    | inl i => exact absurd ⟨hw, hl⟩ (lastW_none_spec a _ hlw i i.isLt)
    | inr b => cases hl; rfl
  | some j =>
    obtain ⟨_, hjw, hja⟩ := lastW_spec bs hlw
    cases w with
    | inr b =>
      cases hl
      exact absurd ⟨rfl, hjw, hja.symm, trivial⟩ (hmax (.inl j))
    | inl i =>
      have hiw : bs[i].isWrite = true := hw
      have hia : bs[i].addr = a := hl
      rcases Nat.lt_trichotomy i.val j.val with e | e | e
      · exact absurd ⟨hiw, hjw, hia.trans hja.symm, e⟩ (hmax (.inl j))
      · have : i = j := Fin.ext e
        subst this; rfl
      · exact absurd ⟨hiw, hia⟩ (lastW_max a _ j hlw i e i.isLt)

variable (cls : AccCls)

theorem bReplay_bytesOfLog : ∀ (log : List Sail.ConcurrencyInterfaceV1.Event)
    (m : Std.ExtHashMap Nat (BitVec 8)) (acc inst : Nat),
    (∀ e ∈ log, Covered cls e) → (∀ e ∈ log, InRange e) →
    bReplay (memFn m) (bytesOfLog cls log m acc inst) = memFn (replayWrites log m)
  | [], _, _, _, _, _ => rfl
  | e :: es, m, acc, inst, hc, hr => by
    have hc' : ∀ e ∈ es, Covered cls e := fun x hx => hc x (List.mem_cons_of_mem _ hx)
    have hr' : ∀ e ∈ es, InRange e := fun x hx => hr x (List.mem_cons_of_mem _ hx)
    have hce := hc e (List.mem_cons_self ..)
    have hre := hr e (List.mem_cons_self ..)
    have hrw : replayWrites (e :: es) m = replayWrites es (applyEvent m e) := rfl
    rw [hrw]
    cases e with
    | memRead pa size va kd tag =>
      cases kd with
      | AK_ifetch u => exact bReplay_bytesOfLog es m acc (inst + 1) hc' hr'
      | _ =>
        simp only [bytesOfLog]
        split
        · rw [bReplay_append, bReplay_reads_both]; exact bReplay_bytesOfLog es m _ _ hc' hr'
        · exact bReplay_bytesOfLog es m _ _ hc' hr'
    | memWrite pa size va kd val tag =>
      cases val with
      | none => exact bReplay_bytesOfLog es m acc inst hc' hr'
      | some v =>
        simp only [bytesOfLog]
        split
        · rw [bReplay_append, bReplay_writes_scalable m _ (writeList_lt pa size v hre),
            ← applyEvent_write m pa size va kd v tag]
          exact bReplay_bytesOfLog es _ _ _ hc' hr'
        · rename_i hn; simp [Covered, hn] at hce
    | _ => exact bReplay_bytesOfLog es m acc inst hc' hr'

end IsaWitness.Std.MemModel.Bridge.Thread
