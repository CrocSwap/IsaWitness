/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Instruction.Atomic.AtomicVisible
public import IsaWitness.Release.Instruction.Atomic.AtomicStoreByte
public import IsaWitness.Cycle.Export.UserAtomicStore

@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.Std.Mem.Store
open IsaWitness.Cycle.Proof.User.Translation (ReadPAInjOn ReadDescDisjoint
  before_data okResult_some)
namespace IsaWitness.Release.Instruction.Atomic
set_option autoImplicit false

variable
  [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
  [hSPr : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
  [hSU : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
  [hSec : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [hMH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [hSS : IsaWitness.ModelIface.Step.S3Straddle.Facts]
  [hWP : IsaWitness.ModelIface.Step.S3WriteP.Facts]
  [hSL : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
include hSL in

theorem atomicSuccess_frame {n : Nat} {va : BitVec 64} {acc : AccessDescriptor}
    {s t : State} {cmp op old v : BitVec (8*n)} {c : Cfg}
    (cfg : cfgAt s va = some c) (atom : Atomic.AtomicAcc acc)
    (ram : DataMemoryBacked s) (sep : ReadDescDisjoint s)
    (inj : ReadPAInjOn s (fun y => y.toNat ∈ (List.range n).map (va.toNat + ·)))
    (low : va.toNat + n ≤ 2^55)
    (lanes : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p → ∀ i < n, (pa + i) / 4096 = pa / 4096 ∧
        el0ReadPA? s (va + BitVec.ofNat 64 i) = some (pa + i))
    (post : Atomic.AtomicPost c va acc cmp op s old t)
    (success : Atomic.result acc.modop old cmp op = (false, v)) :
    ∀ q : BitVec 64, q.toNat < 2^55 → ∀ b, el0ReadByte? t q = some b →
      if va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + n then
        v.extractLsb' (8 * (q.toNat - va.toNat)) 8 = b
      else el0ReadByte? s q = some b := by
  have base : TakenInv s s :=
    ⟨rfl, fun _ h => (h rfl).elim, fun _ _ _ _ _ _ =>
      ⟨fun _ _ _ => rfl, id, fun _ => rfl, .inr rfl⟩, fun _ h => h⟩
  obtain ⟨alt, ha, pa, attrs, ng, gp, ok, _, mem, regs, _⟩ := post
  simp only [success, Bool.false_eq_true, ↓reduceIte] at mem
  have data : (accessOf acc true).fetch = false := by unfold accessOf; rw [atom.gpr]; rfl
  have wr : (accessOf acc true).write = true := by unfold accessOf; rw [atom.gpr]; exact atom.write
  have lane := lanes alt ha pa attrs ng gp ok
  let mid : State := { s with mem := applyUpdate c.ee s.mem alt.update }
  have hm : TakenInv s mid := by
    cases hu : alt.update with
    | none => exact takenInv_congr' (e := s) (by simp [mid, hu, applyUpdate]) rfl base
    | some u => exact takenInv_update_at' base cfg ha hu rfl (by simp [mid, hu])
  have ht : TakenInv s { t with tags := s.tags } :=
    takenInv_store' ram hm cfg data wr ha ok v (fun i hi => (lane i hi).1) rfl mem
  intro q hq b seen
  obtain ⟨x, hx, val, orig⟩ := visible_after_taken ht sep (hFT.cfgAt_regs_only s t q regs) seen
  rw [mem] at val
  by_cases r : va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + n
  · rw [ite_eq_left r]
    have hq' : va + BitVec.ofNat 64 (q.toNat - va.toNat) = q :=
      (add_ofNat_eq_iff (by omega)).mpr (by omega)
    have he := (lane (q.toNat - va.toNat) (by omega)).2
    rw [hq', hx] at he
    rw [Option.some.inj he, storeBytes_get_inside _ _ _ _ (by omega)] at val
    exact Option.some.inj val
  · rw [ite_eq_right r]
    have out : ∀ i < n, pa + i ≠ x := by
      intro i hi eq
      have vi := (lane i hi).2
      rw [eq] at vi
      have add := (add_ofNat_eq_iff (va := va) (i := i) (by omega)).mp (Eq.refl _)
      have al := inj _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, add.symm⟩) q x vi hx
      rw [add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at al
      omega
    have away : OutsideLeafWrite alt.update x := by
      intro u hu i hi
      obtain ⟨_, rd, _⟩ := hAS.walkUpdateIsFlags c (memOf s) (accessOf acc true) va alt u ha hu
      rw [hSL.reads_acc_irrel c (memOf s) (accessOf acc true) Release.readAccess va data] at rd
      exact Ne.symm (sep q va c x cfg hx u.addr rd i hi)
    rw [Std.ExtHashMap.get?_eq_getElem?, hSP.storeBytes_getElem?_out _ _ _ x out,
      applyUpdate_get?_outside _ _ _ _ away] at val
    rw [orig, Std.ExtHashMap.get?_eq_getElem?]
    exact val


end IsaWitness.Release.Instruction.Atomic
