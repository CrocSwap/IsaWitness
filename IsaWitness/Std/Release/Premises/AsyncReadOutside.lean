module
public import IsaWitness.Std.Release.Premises.WalkDisjoint
public import IsaWitness.Std.Arch.Fetch.FetchTransport
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatDefs
import all IsaWitness.Std.Kit.Translate.Internal.View
import all IsaWitness.Std.Arch.Memory.Defs.StoreStmt
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Leak
namespace IsaWitness.Std.Release
set_option autoImplicit false
set_option maxHeartbeats 800000
public section
variable {s t : State}

/-- Only the old descriptor bytes and the byte named by a successful
translation must be stable. This includes a possible hardware leaf update. -/
theorem async_read_local (x : BitVec 64) (cfg : cfgAt t x = cfgAt s x)
    (walk : ∀ c, cfgAt s x = some c →
      ∀ a ∈ (translate c (memOf s) Mem.Store.readAccess x).reads,
        ∀ i < 8, t.mem.get? (a + i) = s.mem.get? (a + i))
    (same : ∀ pa, el0ReadPA? s x = some pa → t.mem.get? pa = s.mem.get? pa) :
    el0ReadByte? t x = el0ReadByte? s x := by
  cases hc : cfgAt s x with
  | none => simp only [el0ReadByte?, cfg, hc, Option.bind_eq_bind, Option.bind_none]
  | some c =>
    have tr : translate c (memOf t) Mem.Store.readAccess x =
        translate c (memOf s) Mem.Store.readAccess x := by
      apply readSetLocal
      intro a ha i hi
      have e := walk c hc a ha i hi
      simp only [Std.ExtHashMap.get?_eq_getElem?] at e
      simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, e]
    unfold Mem.Store.readAccess at tr
    simp only [el0ReadByte?, cfg, hc, Option.bind_eq_bind, Option.bind_some, tr]
    cases ht : okResult (translate c (memOf s) ⟨false, true, false, true⟩ x) with
    | none => rfl
    | some z =>
      obtain ⟨pa, upd⟩ := z
      have p : el0ReadPA? s x = some pa := by
        simp only [el0ReadPA?, hc, Option.bind_eq_bind, Option.bind_some, ht]
        rfl
      have byte : (applyUpdate c.ee t.mem upd).get? pa = (applyUpdate c.ee s.mem upd).get? pa :=
        Mem.Store.applyUpdate_get?_congr' _ _ _ _ _ (same pa p)
      simp only [Option.bind_some, byte]

theorem async_read_outside {ws : List (Nat × BitVec 8)} (x : BitVec 64) (regs : t.regs = s.regs)
    (mem : t.mem = ws.foldl (fun a w => a.insert w.1 w.2) s.mem)
    (dis : DescDisjoint s) (visible : ∀ w ∈ ws, ∃ v, el0ReadPA? s v = some w.1)
    (away : ∀ w ∈ ws, el0ReadPA? s x ≠ some w.1) :
    el0ReadByte? t x = el0ReadByte? s x := by
  apply async_read_local x (cfgAt_regs_only s t x regs)
  · intro c hc a ha i hi
    rw [mem]
    apply fold_bytes_outside
    intro w hw
    obtain ⟨v, hv⟩ := visible w hw
    exact dis v x c w.1 hc hv a ha i hi
  · intro pa hp
    rw [mem]
    exact fold_bytes_outside _ _ _ (fun w hw eq => away w hw (by rw [eq]; exact hp))

end
end IsaWitness.Std.Release
