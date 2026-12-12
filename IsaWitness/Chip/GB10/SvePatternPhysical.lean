/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFetchHyp
public import IsaWitness.Std.Arch.Fetch.FetchWord
import all IsaWitness.Std.Arch.Fetch.V22
import all IsaWitness.Std.Arch.Fetch.FetchControl
import all IsaWitness.Std.Cycle.Defs.Defs

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.UserView
set_option autoImplicit false
open IsaWitness.Std.Translate

/-- Even if an interrupt preempts execution, the initial fetch view is
equivalent to a physical word after the fetch translation update. -/
theorem sve_pattern_physical {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (aligned : s.regs._PC.toNat % 4 = 0) (w : BitVec 32) :
    fetchWord? s s.regs._PC = some w ↔
      ∃ (pa : Nat) (u : Option LeafUpdate) (b0 b1 b2 b3 : BitVec 8),
        okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,u) ∧
        (applyUpdate c.ee s.mem u).get? pa = some b0 ∧
        (applyUpdate c.ee s.mem u).get? (pa + 1) = some b1 ∧
        (applyUpdate c.ee s.mem u).get? (pa + 2) = some b2 ∧
        (applyUpdate c.ee s.mem u).get? (pa + 3) = some b3 ∧
        w = BitVec.append (BitVec.append (BitVec.append b3 b2) b1) b0 := by
  constructor
  · intro view
    have scope : Translate.InScope s s.regs._PC acc c := by cases H.tr <;> assumption
    obtain ⟨pa,u,a,b,d,e,ok,_,rest⟩ := fetchWord_physBytes s _ c scope.cfg aligned w view
    exact ⟨pa,u,a,b,d,e,ok,rest⟩
  rintro ⟨pa,u,b0,b1,b2,b3,translated,h0,h1,h2,h3,word⟩
  obtain ⟨attrs,g,p,alts⟩ := okResult_singleton _ _ _ translated
  obtain ⟨a,_,_,ha,_,fa,_,_⟩ := ifetchAcc_run H.hacc
  subst a
  rw [← fa] at alts
  have hm : (⟨.ok pa attrs g p,u⟩ : Alt) ∈
      (translate c (memOf s) (accessOf acc true) s.regs._PC).alts := by rw [alts]; simp
  cases H.tr with
  | fault k lvl _ _ allFault =>
    have bad := allFault _ hm
    cases bad
  | mapped scope _ allOk =>
    obtain ⟨_,_,_,_,success,nd,_⟩ := allOk _ hm
    cases success
    have lane (i : Nat) (hi : i < 4) :
        el0FetchByte? s (s.regs._PC + BitVec.ofNat 64 i) =
          (applyUpdate c.ee s.mem u).get? (pa + i) := by
      obtain ⟨cfg, address⟩ := fetchWord_translateLane s _ c scope.cfg aligned pa u translated i hi
      simp [el0FetchByte?,cfg,address,need,nd i hi]
    have view : fetchWord? s s.regs._PC = some w := by
      have e0 : el0FetchByte? s s.regs._PC = some b0 := by simpa using (lane 0 (by decide)).trans h0
      have e1 : el0FetchByte? s (s.regs._PC + 1) = some b1 := (lane 1 (by decide)).trans h1
      have e2 : el0FetchByte? s (s.regs._PC + 2) = some b2 := (lane 2 (by decide)).trans h2
      have e3 : el0FetchByte? s (s.regs._PC + 3) = some b3 := (lane 3 (by decide)).trans h3
      unfold fetchWord?
      rw [e0,e1,e2,e3,word]
      rfl
    exact view
end IsaWitness.Chip.GB10
end
