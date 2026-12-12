module
public import IsaWitness.Std.Cycle.Proof.OrderedCutImageV3
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FlatStoreIndex

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false
public section

theorem storeRanges_before {ns : List Nat} {start : Nat}
    (pos : ∀ n ∈ ns, 0 < n) (fit : start + ns.sum ≤ 2^64) (n i : Nat) (hi : i < ns.sum) :
    (true, BitVec.ofNat 64 (start + i)) ∈ (flatAccessBytes (storeRanges start ns)).take n ↔ i < n := by
  have eq := storeRanges_index start ns i hi
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro hn
    apply storeRanges_separated pos fit n _ h
    apply List.mem_of_getElem? (i := i - n)
    rw [List.getElem?_drop, show n + (i - n) = i by omega, eq]
  · intro h
    apply List.mem_of_getElem? (i := i)
    rw [List.getElem?_take, ite_eq_left h, eq]

/-- Every readable byte before the cut matches the successful flat image.
The remaining readable bytes match their original values. -/
theorem CutCoupled.abort_range_imageV3 {H : Handler} {cs : List CallKind} {p : Prog} {s f t g : State}
    (coupled : CutCoupled H plainAccsR plainWritesR p s f)
    (calls : CallReplays H plainWritesR cs)
    (hc : p.Calls cs) (na : .atomic ∉ cs) (hd : p.DrawsSafe)
    (flat : Prog.runWith H p f = .ok () g)
    (real : Prog.runWith (fun c => c.run) p s = .error (.User (.Error_ExceptionTaken ())) t)
    (nsve : NoSveData s t) {ns : List Nat} {start : Nat}
    (log : accLogR H plainAccsR p f = storeRanges start ns)
    (pos : ∀ n ∈ ns, 0 < n) (low : start + ns.sum ≤ 2^55)
    (old : BitVec 64 → BitVec 8) :
    ∃ n < ns.sum, EventsPrefix s t ∧
      (∀ b, b ∈ runBytesV3 s t ↔ b ∈ (accBytes (storeRanges start ns)).take n) ∧
      ∀ i < ns.sum,
        let q := BitVec.ofNat 64 (start + i)
        (∀ b, Translate.el0ReadByte? s q = some b → old q = b) →
        ∀ b, Translate.el0ReadByte? t q = some b →
          (if i < n then imageByte g q else old q) = b := by
  obtain ⟨n, hn, pref, bytes, img⟩ := coupled.abort_imageV3 calls hc na hd flat real nsve old
  rw [log, storeRanges_length] at hn
  rw [log] at bytes img
  refine ⟨n, hn, pref, bytes, ?_⟩
  intro i hi q ha b hb
  have fit : start + ns.sum ≤ 2^64 := by omega
  have hq : q.toNat < 2^55 := by
    unfold q
    rw [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have h := img q hq ha (storeRanges_separated pos fit n q) b hb
  simp only [q, storeRanges_before pos fit n i hi] at h
  exact h

end
end IsaWitness.Std.Leak
