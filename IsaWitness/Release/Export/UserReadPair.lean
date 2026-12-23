/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Interface.NormalLeaf
public import IsaWitness.Release.Export.UserReadFlat
import IsaWitness.Release.TwoRun.ReadReadyFrame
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
namespace IsaWitness.Release.Export.UserReadPair
set_option autoImplicit false
set_option maxRecDepth 20000

/-- After a planned EL0 read, every read that was ready is still ready. The registers, the
separation from descriptors, Normal memory types and all readable bytes are unchanged.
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

/-! ## A 16-byte pair in the synthetic page -/

open IsaWitness.Release.Instruction.Atomic.Synthetic
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (config storeAcc)
open IsaWitness.Release.Export.UserFaultExamples (nextPage)

private def loadAcc : AccessDescriptor :=
  { storeAcc with write := false, read := true, exclusive := false, atomicop := false,
                  rcw := false }

private def plan (k : Nat) : List (Nat × Option LeafUpdate) :=
  (List.range 16).map fun i => (0x20000 + (k + i), none)

private theorem addr (k i : Nat) :
    BitVec.ofNat 64 k + BitVec.ofNat 64 i = BitVec.ofNat 64 (k + i) :=
  (BitVec.ofNat_add k i).symm

private theorem byteCfg (i : Nat) (hi : i < 32) : cfgAt st (BitVec.ofNat 64 i) = some config := by
  have high : ∀ j : Fin 32, (BitVec.ofNat 64 j.val).getLsbD 55 = (4096#64).getLsbD 55 := by decide
  rw [← nextPage.cfg]
  exact IsaWitness.ModelIface.Arch.S3Straddle.Facts.cfgAt_sameVARange (hMF := inferInstance)
    st _ _ (high ⟨i, hi⟩)

private def clean (i : Nat) : Bool :=
  let r := translate config byte ⟨false, true, false, true⟩ (BitVec.ofNat 64 i)
  match okResult r with
  | some (pa, none) => pa == 0x20000 + i && r.reads.all (· < 0x4000)
  | _ => false

private theorem byteClean (i : Nat) (hi : i < 32) : clean i = true := by
  have h : ∀ j : Fin 32, clean j.val = true := by decide +kernel
  exact h ⟨i, hi⟩

private theorem byteRead (i : Nat) (hi : i < 32) :
    readAt? st (BitVec.ofNat 64 i) true = some (0x20000 + i, none) := by
  have h := byteClean i hi
  unfold readAt?
  rw [byteCfg i hi, mem]
  unfold clean at h
  dsimp only at h
  split at h
  · next pa e =>
    have := (Bool.and_eq_true _ _ ▸ h).1
    rw [show 0x20000 + i = pa from (eq_of_beq this).symm]
    exact e
  · cases h

private theorem byteScope (i : Nat) (hi : i < 32) :
    InScope st (BitVec.ofNat 64 i) loadAcc config :=
  { nextPage with
    cfg := byteCfg i hi
    descMem := by
      intro a ha j hj
      have b := dataBacked.walkBacked _ config (byteCfg i hi) (accessOf loadAcc true) rfl a ha j hj
      simpa [Cycle.BackedRam, isMMIO, Bool.or_eq_true] using b }

private theorem planned (k : Nat) (hk : k + 16 ≤ 32) (al : isAligned (BitVec.ofNat 64 k) 16 = true) :
    readPlan st (BitVec.ofNat 64 k) 16 = some (plan k) := by
  unfold readPlan
  rw [al]
  have go (xs : List Nat) (b : ∀ i ∈ xs, i < 16) :
      xs.mapM (fun i => readAt? st (BitVec.ofNat 64 k + BitVec.ofNat 64 i) true) =
        some (xs.map fun i => (0x20000 + (k + i), none)) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      have hi := b i List.mem_cons_self
      rw [List.mapM_cons, addr, byteRead (k + i) (by omega),
        ih fun j hj => b j (List.mem_cons_of_mem _ hj)]
      rfl
  exact go _ fun _ h => List.mem_range.mp h

private theorem unchanged (l : List (Nat × Option LeafUpdate)) (h : ∀ q ∈ l, q.2 = none)
    (m : Std.ExtHashMap Nat (BitVec 8)) :
    l.foldl (fun m q => applyUpdate config.ee m q.2) m = m := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [List.foldl_cons, h q List.mem_cons_self]
    exact ih fun p hp => h p (List.mem_cons_of_mem _ hp)

private theorem little : runVal (BigEndian loadAcc.acctype) st = some false := by
  unfold runVal
  rw [show loadAcc.acctype = .AccessType_GPR from rfl,
    IsaWitness.Std.LdstKit.bigEndian_run st user.el0 user.aarch64 user.noAArch32Above user.aa64el0]
  decide +kernel

private theorem halfReady (k : Nat) (hk : k + 16 ≤ 32)
    (al : isAligned (BitVec.ofNat 64 k) 16 = true) :
    ReadReady st (BitVec.ofNat 64 k) loadAcc 16 false := by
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
    obtain rfl := Option.some.inj ((byteCfg (k + i) (by omega)).symm.trans hc)
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    have h := byteClean (k + i) (by omega)
    unfold clean at h
    dsimp only at h
    split at h
    · have low := List.all_eq_true.mp (Bool.and_eq_true _ _ ▸ h).2 a (by rw [← mem]; exact ha)
      have := of_decide_eq_true low
      change 0x20000 + (k + q) ≠ a + j
      omega
    · cases h
  · intro i hi
    unfold planUpd
    rw [unchanged _ (fun q hq => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hq)
      rfl)]
    have e : (plan k).getD i (0, none) = (0x20000 + (k + i), none) := by
      unfold plan
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
      rfl
    rw [e]
    exact (page i hi).1
  · rw [← BitVec.testBit_toNat, size]
    exact Nat.testBit_lt_two_pow (by omega)

/-- Both 16-byte halves are ready in one state, and the first read runs. -/
theorem inputs : ∃ (s t : State) (acc : AccessDescriptor) (v : BitVec (16 * 8)),
    ReadReady s 0#64 acc 16 false ∧ ReadReady s 16#64 acc 16 false ∧ ReadDescDisjoint s ∧
      (Mem.Call.read 0#64 16 acc).run s = .ok v t := by
  have first := halfReady 0 (by decide) (by decide)
  obtain ⟨_, dis, _, _, _, rfl⟩ := readablePage
  obtain ⟨C, plan, I, A, M, size, pairSize, scope, planEq, planOk, present, little, ordered, _, _⟩ :=
    first
  obtain ⟨v, t, _, run, _⟩ := SvebM1b.readCallPlan st 0#64 loadAcc 16 false C plan I A M
    size pairSize scope planEq planOk present little ordered
  exact ⟨st, t, loadAcc, v, halfReady 0 (by decide) (by decide),
    halfReady 16 (by decide) (by decide), dis, run rfl⟩

end IsaWitness.Release.Export.UserReadPair
end
