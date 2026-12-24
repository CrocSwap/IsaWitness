/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Interface.NormalLeaf
public import IsaWitness.Release.Export.UserReadFlat
import IsaWitness.Release.TwoRun.ReadReadyFrame
import IsaWitness.Release.TwoRun.ReadWalkFrame
import IsaWitness.Release.Instruction.Atomic.Synthetic.ReadMap
import IsaWitness.Release.Export.UserWriteFaultExample
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Arch.Export.SvebReadPlan
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

/-!
# Two planned reads in one instruction

A load pair may make two reads. Hardware may set access flags during the first one, so
the memory can differ before the second. The second read is ready all the same.
-/

public noncomputable section
open ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Leak IsaWitness.Std.Mem.Store
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint)
namespace IsaWitness.Release.Export.ReadPair
set_option autoImplicit false
set_option maxRecDepth 20000

/-- After a planned EL0 read, every read that was ready is still ready, if no byte that EL0 can read
belongs to a descriptor (`ReadDescDisjoint s`). The registers, this separation from descriptors,
Normal memory types and all readable bytes are unchanged.
The two spans are unrelated: they may be unaligned, overlap or cross pages. -/
theorem readReady_after_read {s t : State} {va vb : BitVec 64} {n m : Nat}
    {acc acc' : AccessDescriptor} {pair pair' : Bool} {v : BitVec (n * 8)}
    (first : ReadReady s va acc n pair) (second : ReadReady s vb acc' m pair')
    (dis : ReadDescDisjoint s)
    (run : (Mem.Call.readP va n acc pair).run s = .ok v t ∨
      (pair = false ∧ (Mem.Call.read va n acc).run s = .ok (cast (by rfl) v) t)) :
    ReadReady t vb acc' m pair' ∧ t.regs = s.regs ∧ ReadDescDisjoint t ∧
      (∀ x, NormalLeaf s x → NormalLeaf t x) ∧
      ∀ x, el0ReadByte? t x = el0ReadByte? s x :=
  TwoRun.ReadReadyFrame.after_read first second dis run

/-! ## A 16-byte pair that sets the access flag

The synthetic page with the access flag of its leaf descriptor clear. The registers turn
hardware updates on, so the first read writes the flag before the second read. -/

open IsaWitness.Release.Instruction.Atomic.Synthetic
open IsaWitness.Release.TwoRun.PairReadScopeAF
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (config storeAcc)
open IsaWitness.Release.Export.UserFaultExamples (nextPage)

/-- Bit 2 of the byte at `0x3001` is the access flag of the leaf descriptor. -/
private def clear : State := { st with mem := st.mem.insert 0x3001 3#8 }

private def clearByte (x : Nat) : BitVec 8 := if x = 0x3001 then 3#8 else byte x

private theorem clearGet (x : Nat) :
    clear.mem.get? x = if x = 0x3001 then some 3#8 else st.mem.get? x := by
  change (st.mem.insert 0x3001 3#8).get? x = _
  simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, beq_iff_eq,
    eq_comm (a := 0x3001)]

private theorem clearMem : memOf clear = clearByte := by
  funext x
  change clear.mem.getD x 0 = _
  rw [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, clearGet]
  unfold clearByte
  split
  · rfl
  · rw [← congrFun mem x]
    change _ = st.mem.getD x 0
    rw [Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.get?_eq_getElem?]

private theorem kept (x : Nat) (h : (st.mem.get? x).isSome = true) :
    (clear.mem.get? x).isSome = true := by
  rw [clearGet]
  split
  · rfl
  · exact h

private theorem clearCfg (x : BitVec 64) : cfgAt clear x = cfgAt st x :=
  IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
    (hMF := inferInstance) st clear x rfl

/-- The two states differ only in the access flag. -/
private theorem flagOnly (a : Nat) (ha : a % 8 = 0) :
    Bits10 (readDesc (memOf clear) config.ee a).toNat (readDesc (memOf st) config.ee a).toNat := by
  rw [clearMem, mem]
  by_cases h : a = 0x3000
  · subst h
    rw [show readDesc clearByte config.ee 0x3000 = 0x20343#64 by decide +kernel,
      show readDesc byte config.ee 0x3000 = 0x20343#64 ||| 1#64 <<< 10 by decide +kernel]
    intro k hk
    rw [testBit_orAF]
    simp [hk]
  · have same (i : Nat) (hi : i < 8) : clearByte (a + i) = byte (a + i) :=
      ite_eq_right (by omega)
    have e : readDesc clearByte config.ee a = readDesc byte config.ee a := by
      unfold readDesc
      rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
      simp only [List.foldl_cons, List.foldl_nil, same 0 (by decide), same 1 (by decide),
        same 2 (by decide), same 3 (by decide), same 4 (by decide), same 5 (by decide),
        same 6 (by decide), same 7 (by decide)]
    rw [e]
    exact fun _ _ => rfl

private theorem apart : ReadDescDisjoint clear := by
  obtain ⟨_, dis, _, _, _, rfl⟩ := readablePage
  refine (TwoRun.ReadWalkFrame.preserve dis nextPage.cfg clearCfg (by decide +kernel)
    flagOnly ?_).1
  intro x pa hp
  have := split_offset hp
  rw [clearGet, ite_eq_right (by omega)]

private def update : LeafUpdate := ⟨0x3000, 0x20343#64, 0x20743#64⟩

private def loadAcc : AccessDescriptor :=
  { storeAcc with write := false, read := true, exclusive := false, atomicop := false,
                  rcw := false }

private def plan (k : Nat) : List (Nat × Option LeafUpdate) :=
  (List.range 16).map fun i => (0x20000 + (k + i), some update)

private theorem addr (k i : Nat) :
    BitVec.ofNat 64 k + BitVec.ofNat 64 i = BitVec.ofNat 64 (k + i) :=
  (BitVec.ofNat_add k i).symm

private theorem byteCfg (i : Nat) (hi : i < 32) : cfgAt st (BitVec.ofNat 64 i) = some config := by
  have high : ∀ j : Fin 32, (BitVec.ofNat 64 j.val).getLsbD 55 = (4096#64).getLsbD 55 := by decide
  rw [← nextPage.cfg]
  exact IsaWitness.ModelIface.Arch.S3Straddle.Facts.cfgAt_sameVARange (hMF := inferInstance)
    st _ _ (high ⟨i, hi⟩)

private def writes (i : Nat) : Bool :=
  let r := translate config clearByte ⟨false, true, false, true⟩ (BitVec.ofNat 64 i)
  match okResult r with
  | some (pa, some u) => (pa == 0x20000 + i && u.addr == 0x3000 && u.old == 0x20343#64 &&
      u.new == 0x20743#64) && r.reads.all (· < 0x4000)
  | _ => false

private theorem byteWrites (i : Nat) (hi : i < 32) : writes i = true := by
  have h : ∀ j : Fin 32, writes j.val = true := by decide +kernel
  exact h ⟨i, hi⟩

private theorem byteRead (i : Nat) (hi : i < 32) :
    readAt? clear (BitVec.ofNat 64 i) true = some (0x20000 + i, some update) := by
  have h := byteWrites i hi
  unfold readAt?
  rw [clearCfg, byteCfg i hi, clearMem]
  unfold writes at h
  dsimp only at h
  split at h
  · next pa u e =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hp, ha⟩, ho⟩, hn⟩, -⟩ := h
    obtain ⟨a, o, n⟩ := u
    cases ha; cases ho; cases hn; cases hp
    exact e
  · cases h

private theorem byteScope (i : Nat) (hi : i < 32) :
    InScope clear (BitVec.ofNat 64 i) loadAcc config := by
  refine IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts.inScope_transport
    (hMF := inferInstance) (s := st) ?_ rfl
    (translate_reads_eq10 config _ _ _ _ flagOnly) kept
  exact { nextPage with
      cfg := byteCfg i hi
      descMem := by
        intro a ha j hj
        have b := dataBacked.walkBacked _ config (byteCfg i hi) (accessOf loadAcc true) rfl a ha
          j hj
        simpa [Cycle.BackedRam, isMMIO, Bool.or_eq_true] using b }

private theorem planned (k : Nat) (hk : k + 16 ≤ 32)
    (al : isAligned (BitVec.ofNat 64 k) 16 = true) :
    readPlan clear (BitVec.ofNat 64 k) 16 = some (plan k) := by
  unfold readPlan
  rw [al]
  have go (xs : List Nat) (b : ∀ i ∈ xs, i < 16) :
      xs.mapM (fun i => readAt? clear (BitVec.ofNat 64 k + BitVec.ofNat 64 i) true) =
        some (xs.map fun i => (0x20000 + (k + i), some update)) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      have hi := b i List.mem_cons_self
      rw [List.mapM_cons, addr, byteRead (k + i) (by omega),
        ih fun j hj => b j (List.mem_cons_of_mem _ hj)]
      rfl
  exact go _ fun _ h => List.mem_range.mp h

private theorem stays (ee : Bool) (l : List (Nat × Option LeafUpdate)) {x : Nat} :
    ∀ {m : Std.ExtHashMap Nat (BitVec 8)}, (m.get? x).isSome = true →
      ((l.foldl (fun m q => applyUpdate ee m q.2) m).get? x).isSome = true := by
  induction l with
  | nil => exact id
  | cons q l ih => exact fun h => ih (isSome_applyUpdate_mono ee _ q.2 h)

private theorem little : runVal (BigEndian loadAcc.acctype) clear = some false := by
  unfold runVal
  rw [show loadAcc.acctype = .AccessType_GPR from rfl,
    IsaWitness.Std.LdstKit.bigEndian_run clear user.el0 user.aarch64 user.noAArch32Above
      user.aa64el0]
  decide +kernel

private theorem halfReady (k : Nat) (hk : k + 16 ≤ 32)
    (al : isAligned (BitVec.ofNat 64 k) 16 = true) :
    ReadReady clear (BitVec.ofNat 64 k) loadAcc 16 false := by
  have size : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have page (i : Nat) (hi : i < 16) :
      Cycle.BackedRam st (0x20000 + (k + i)) := backed _ (.inr (by omega))
  refine ⟨config, plan k, byteScope k (by omega), ⟨.inl rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide, nofun, ?_,
    planned k hk al, ⟨?_, ?_, ?_⟩, ?_, little, fun _ => al, by omega, ?_⟩
  · intro i hi
    rw [addr]
    exact byteScope (k + i) (by omega)
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    exact (page i (List.mem_range.mp hi)).2
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    have := List.mem_range.mp hi
    change 0x20000 + (k + i) + 1 ≤ 2 ^ 56
    omega
  · intro i hi c hc a ha j hj p hp
    rw [addr] at hc ha
    obtain rfl := Option.some.inj (((clearCfg _).trans (byteCfg (k + i) (by omega))).symm.trans hc)
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    have h := byteWrites (k + i) (by omega)
    unfold writes at h
    dsimp only at h
    split at h
    · have low := List.all_eq_true.mp (Bool.and_eq_true _ _ ▸ h).2 a (by rw [← clearMem]; exact ha)
      have := of_decide_eq_true low
      change 0x20000 + (k + q) ≠ a + j
      omega
    · cases h
  · intro i hi
    have e : (plan k).getD i (0, none) = (0x20000 + (k + i), some update) := by
      unfold plan
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
      rfl
    rw [e]
    exact stays _ _ (kept _ (page i hi).1)
  · rw [← BitVec.testBit_toNat, size]
    exact Nat.testBit_lt_two_pow (by omega)

private theorem sets (m : Std.ExtHashMap Nat (BitVec 8)) :
    (applyUpdate false m (some update)).get? 0x3001 = some 7#8 := by
  unfold applyUpdate
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, Std.ExtHashMap.get?_eq_getElem?,
    Std.ExtHashMap.getElem?_insert]
  rfl

private theorem written (l : List (Nat × Option LeafUpdate)) (h : ∀ q ∈ l, q.2 = some update) :
    ∀ m : Std.ExtHashMap Nat (BitVec 8), m.get? 0x3001 = some 7#8 →
      (l.foldl (fun m q => applyUpdate false m q.2) m).get? 0x3001 = some 7#8 := by
  induction l with
  | nil => exact fun _ h => h
  | cons q l ih =>
    intro m _
    rw [List.foldl_cons, h q List.mem_cons_self]
    exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) _ (sets m)

/-- Both 16-byte halves are ready in one state, and the first read runs. It changes memory: byte
0x3001 goes from 3 to 7. In this state that is the access flag of the leaf descriptor both reads
use; the private lemmas above show it, the statement does not. -/
theorem sets_flag : ∃ (s t : State) (acc : AccessDescriptor) (v : BitVec (16 * 8)),
    ReadReady s 0#64 acc 16 false ∧ ReadReady s 16#64 acc 16 false ∧ ReadDescDisjoint s ∧
      (Mem.Call.read 0#64 16 acc).run s = .ok v t ∧
      s.mem.get? 0x3001 = some 3#8 ∧ t.mem.get? 0x3001 = some 7#8 := by
  have first := halfReady 0 (by decide) (by decide)
  obtain ⟨C, l, I, A, M, size, pairSize, scope, planEq, planOk, present, little, ordered, _, _⟩ :=
    first
  obtain ⟨v, t, _, run, _, _, _, _, mem, _⟩ := SvebM1b.readCallPlan clear 0#64 loadAcc 16 false
    C l I A M size pairSize scope planEq planOk present little ordered
  refine ⟨clear, t, loadAcc, v, halfReady 0 (by decide) (by decide),
    halfReady 16 (by decide) (by decide), apart, run rfl, ?_, ?_⟩
  · rw [clearGet]; rfl
  · obtain rfl := Option.some.inj (I.cfg.symm.trans (byteScope 0 (by decide)).cfg)
    obtain rfl := Option.some.inj (planEq.symm.trans (planned 0 (by decide) (by decide)))
    rw [mem, show config.ee = false by decide +kernel]
    unfold planUpd
    rw [show (plan 0).take 16 = (0x20000, some update) :: (plan 0).tail by rfl, List.foldl_cons]
    refine written _ (fun q hq => ?_) _ (sets _)
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_tail hq)
    rfl

/-- The premises of `readReady_after_read` hold together. In `sets_flag` the first read also changes
the access flag. -/
theorem inputs : ∃ (s t : State) (acc : AccessDescriptor) (v : BitVec (16 * 8)),
    ReadReady s 0#64 acc 16 false ∧ ReadReady s 16#64 acc 16 false ∧ ReadDescDisjoint s ∧
      (Mem.Call.read 0#64 16 acc).run s = .ok v t := by
  obtain ⟨s, t, acc, v, lo, hi, dis, run, -, -⟩ := sets_flag
  exact ⟨s, t, acc, v, lo, hi, dis, run⟩

end IsaWitness.Release.Export.ReadPair
end
