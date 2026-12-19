/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.UserZero
public import IsaWitness.Cycle.Export.UserReadMap
public import IsaWitness.ModelIface.Arch.Interface.S3Straddle
open IsaWitness.Std.Leak IsaWitness.Std.UserView IsaWitness.Std.Cycle

open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Cycle.Proof.User.Effects
open IsaWitness.Cycle.Proof.User.Translation (okResult_some)
namespace IsaWitness.Release.Export.UserZero
set_option autoImplicit false
public section

theorem zero_visible_image
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    {s t : State} {base : BitVec 56} {n : Nat}
    (z : ZeroImage base n s t)
    (away : ∀ j < n, ∀ va c, cfgAt s va = some c →
      ∀ a ∈ (translate c (memOf s) zeroReadAcc va).reads,
        ∀ i < 8, a + i ≠ (base + BitVec.ofNat 56 j).toNat) (x : BitVec 64) :
    el0ReadPA? t x = el0ReadPA? s x ∧ el0WritePA? t x = el0WritePA? s x ∧
    (∀ j < n, el0ReadPA? s x = some (base + BitVec.ofNat 56 j).toNat →
      isMMIO (base + BitVec.ofNat 56 j).toNat = false → el0ReadByte? t x = some 0#8) ∧
    ((∀ j < n, el0ReadPA? s x ≠ some (base + BitVec.ofNat 56 j).toNat) →
      el0ReadByte? t x = el0ReadByte? s x) := by
  obtain ⟨r, w, off⟩ := zero_visible_pa_and_outside z away x
  refine ⟨r, w, ?_, off⟩
  intro j hj addr ram
  have cfg := hFT.cfgAt_regs_only s t x z.2.2.1
  cases hc : cfgAt s x with
  | none => simp [el0ReadPA?, hc] at addr
  | some c =>
    have tr : translate c (memOf t) zeroReadAcc x = translate c (memOf s) zeroReadAcc x := by
      apply IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts.readSetLocal
      intro a ha i hi
      have eq := z.2.1 (a + i) (fun k hk => away k hk x c hc a ha i hi)
      simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, eq]
    cases ok : okResult (translate c (memOf s) zeroReadAcc x) with
    | none => simp [el0ReadPA?, hc, ok] at addr
    | some pair =>
      obtain ⟨p, u⟩ := pair
      have eq : p = (base + BitVec.ofNat 56 j).toNat := by
        simpa [el0ReadPA?, hc, ok] using addr
      subst p
      have safe : OutsideLeafWrite u (base + BitVec.ofNat 56 j).toNat := by
        intro upd hu i hi
        obtain ⟨a, ng, gp, one⟩ := okResult_some ok
        have mem : (⟨.ok (base + BitVec.ofNat 56 j).toNat a ng gp, u⟩ : Alt) ∈
            (translate c (memOf s) zeroReadAcc x).alts := by
          rw [one]; exact List.mem_singleton_self _
        obtain ⟨_, rd, _⟩ := hAS.walkUpdateIsFlags _ _ _ _ _ upd mem hu
        exact away j hj x c hc upd.addr rd i hi
      have post := hAS.applyUpdate_get?_outside c.ee t.mem u _ safe
      simp only [z.1 j hj] at post
      simp at ram
      simpa [el0ReadByte?, cfg, hc, tr, ok, need, ram,
        Std.ExtHashMap.get?_eq_getElem?] using post

end
end IsaWitness.Release.Export.UserZero
