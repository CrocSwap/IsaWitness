/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L3A.AsyncDesc
public import IsaWitness.Cycle.Interface.L6Premises

@[expose] public noncomputable section

/-! # L6 Lane L3A (M8): `AsyncReadOutside` — `el0ReadByte?` and `ReadableLeaf` async transport -/

open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Leak

namespace IsaWitness.Cycle.Proof.L6.L3A
set_option autoImplicit false

/-- Physical address an aligned EL0 data read of `va` reaches. -/
def el0ReadPA? (s : State) (va : BitVec 64) : Option Nat :=
  (cfgAt s va).bind fun c =>
    (okResult (translate c (memOf s) readAccess va)).map Prod.fst

theorem async_read_local [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {s t : State} (x : BitVec 64) (cfg : cfgAt t x = cfgAt s x)
    (walk : ∀ c, cfgAt s x = some c →
      ∀ a ∈ (translate c (memOf s) readAccess x).reads,
        ∀ i < 8, t.mem.get? (a + i) = s.mem.get? (a + i))
    (same : ∀ pa, el0ReadPA? s x = some pa → t.mem.get? pa = s.mem.get? pa) :
    el0ReadByte? t x = el0ReadByte? s x := by
  unfold el0ReadByte?
  cases hc : cfgAt s x with
  | none => simp [cfg, hc]
  | some c =>
    have tr : translate c (memOf t) readAccess x = translate c (memOf s) readAccess x := by
      apply hPW.readSetLocal
      intro a ha i hi
      have e := walk c hc a ha i hi
      simp only [Std.ExtHashMap.get?_eq_getElem?] at e
      simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, e]
    unfold readAccess at tr
    rw [cfg, hc]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [tr]
    cases ht : okResult (translate c (memOf s) ⟨false, true, false, true⟩ x) with
    | none => rfl
    | some z =>
      obtain ⟨pa, upd⟩ := z
      have p : el0ReadPA? s x = some pa := by
        unfold el0ReadPA? readAccess
        rw [hc]
        simp only [Option.bind_eq_bind, Option.bind_some]
        rw [ht]
        rfl
      have byte : (applyUpdate c.ee t.mem upd).get? pa = (applyUpdate c.ee s.mem upd).get? pa :=
        applyUpdate_get?_congr c.ee t.mem s.mem upd pa (same pa p)
      simp only [Option.bind_some, byte]

theorem async_read_outside_writes [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {s t : State} {ws : List (Nat × BitVec 8)} (x : BitVec 64) (regs : t.regs = s.regs)
    (mem : t.mem = ws.foldl (fun a w => a.insert w.1 w.2) s.mem)
    (awayWalk : ∀ w ∈ ws, ∀ c, cfgAt s x = some c →
      ∀ a ∈ (translate c (memOf s) readAccess x).reads, ∀ i < 8, w.1 ≠ a + i)
    (awayByte : ∀ w ∈ ws, el0ReadPA? s x ≠ some w.1) :
    el0ReadByte? t x = el0ReadByte? s x := by
  apply async_read_local x (hFT.cfgAt_regs_only s t x regs)
  · intro c hc a ha i hi
    rw [mem]
    exact fold_bytes_outside ws s.mem (fun w hw => awayWalk w hw c hc a ha i hi)
  · intro pa hp
    rw [mem]
    exact fold_bytes_outside ws s.mem (fun w hw eq => awayByte w hw (by rw [eq]; exact hp))

end IsaWitness.Cycle.Proof.L6.L3A
