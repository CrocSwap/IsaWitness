module
public import IsaWitness.Std.Release.Premises.WalkDisjoint
public import IsaWitness.Std.Arch.Fetch.FetchTransport
public import IsaWitness.Std.UserView.Leak.FlatWritePA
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
    (hkeep : ∀ va c, cfgAt s va = some c →
      ∀ a ∈ (translate c (memOf s) Mem.Store.readAccess va).reads,
        ∀ i < 8, t.mem.get? (a + i) = s.mem.get? (a + i))
include hkeep

/-- Equality on the old data walk suffices even for instruction accesses. -/
theorem async_translate {va : BitVec 64} {c : Cfg} (cfg : cfgAt s va = some c) (acc : Access) :
    translate c (memOf t) acc va = translate c (memOf s) acc va := by
  apply readSetLocal
  intro a ha i hi
  have e := hkeep va c cfg a (reads_subset_data c _ acc va ha) i hi
  simp only [Std.ExtHashMap.get?_eq_getElem?] at e
  simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, e]

variable (regs : t.regs = s.regs)
include regs

theorem async_pa (x : BitVec 64) :
    el0ReadPA? t x = el0ReadPA? s x ∧ el0WritePA? t x = el0WritePA? s x := by
  have same := cfgAt_regs_only s t x regs
  cases cfg : cfgAt s x with
  | none => simp only [el0ReadPA?, el0WritePA?, same, cfg, Option.bind_eq_bind, Option.bind_none, and_self]
  | some c =>
    have rd := async_translate hkeep cfg ⟨false,true,false,true⟩
    have wr := async_translate hkeep cfg ⟨false,false,true,true⟩
    constructor
    · simp only [el0ReadPA?, same, cfg, Option.bind_eq_bind, Option.bind_some, rd]
    · simp only [el0WritePA?, same, cfg, Option.bind_eq_bind, Option.bind_some, wr]

theorem async_desc (dis : DescDisjoint s) : DescDisjoint t := by
  intro x y c pa cfg hp
  rw [cfgAt_regs_only s t y regs] at cfg
  rw [(async_pa hkeep regs x).1] at hp
  rw [async_translate hkeep cfg]
  exact dis x y c pa cfg hp

theorem async_inj {S : BitVec 64 → Prop} (inj : El0PAInjOn s S) : El0PAInjOn t S := by
  intro x hx y pa px py
  rw [(async_pa hkeep regs x).1] at px
  rw [(async_pa hkeep regs y).1] at py
  exact inj x hx y pa px py

omit hkeep in
theorem async_visible {ws : List (Nat × BitVec 8)}
    (mem : t.mem = ws.foldl (fun a w => a.insert w.1 w.2) s.mem)
    (visible : ∀ w ∈ ws, ∃ x, el0ReadPA? s x = some w.1)
    (dis : DescDisjoint s) {S : BitVec 64 → Prop} (inj : El0PAInjOn s S) :
    DescDisjoint t ∧ El0PAInjOn t S ∧ ∀ va, cfgAt t va = cfgAt s va := by
  have same : ∀ va c, cfgAt s va = some c →
      ∀ a ∈ (translate c (memOf s) Mem.Store.readAccess va).reads,
        ∀ i < 8, t.mem.get? (a + i) = s.mem.get? (a + i) := by
    intro va c cfg a ha i hi
    rw [mem]
    apply fold_bytes_outside
    intro w hw
    obtain ⟨x, h⟩ := visible w hw
    exact dis x va c w.1 cfg h a ha i hi
  exact ⟨async_desc same regs dis, async_inj same regs inj, fun va => cfgAt_regs_only s t va regs⟩

end
end IsaWitness.Std.Release
