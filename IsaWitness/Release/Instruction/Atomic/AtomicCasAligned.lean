/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Instruction.Atomic.AtomicPage
@[expose] public noncomputable section
open IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.Std.Mem.Store
open IsaWitness.Cycle.Proof.User.Translation (ReadPAInjOn ReadDescDisjoint
  before_data okResult_some)
namespace IsaWitness.Release.Instruction.Atomic
set_option autoImplicit false

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]

variable [hTranslateInternalL2TopAddr :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
variable [hTranslateInternalL2TopFull :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
variable [hTranslateInternalL2TopFrame :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
variable [hTranslateInternalWpDet :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
variable [hTranslateInternalL2Loop :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
variable [hTranslateInternalL2Pre :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
variable [hTranslateInternalL2AFDB :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
variable [hTranslateInternalL2Igp :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
variable [hTranslateInternalL2S1Top :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
variable [hTranslateInternalL2Tail :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
variable [hFetchFetchTransport :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
variable [hFetchFetchControl :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
variable [hFetchFetchWord :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]

variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
  [hSU : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]

variable
  [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [hSPr : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
  [hSec : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [hMH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [hSS : IsaWitness.ModelIface.Step.S3Straddle.Facts]
  [hWP : IsaWitness.ModelIface.Step.S3WriteP.Facts]
  [hSL : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]

theorem atomic_mismatch_frame {n : Nat} {va : BitVec 64} {acc : AccessDescriptor}
    {s t sX : State} {cmp op old : BitVec (8*n)} {c : Cfg} {W : Footprint}
    (inv : ExecInvW W sX s) (cfg : cfgAt s va = some c) (atom : Atomic.AtomicAcc acc)
    (sepX : ReadDescDisjoint sX)
    (post : Atomic.AtomicPost c va acc cmp op s old t)
    (e : (Atomic.result acc.modop old cmp op).1 = true) :
    ∀ q : BitVec 64, q.toNat < 2^55 → ∀ b, el0ReadByte? t q = some b →
      el0ReadByte? s q = some b := by
  have sep := (IsaWitness.Cycle.Proof.User.Translation.read_map_call inv).1 sepX
  intro q _ b seen
  obtain ⟨alt, ha, pa, attrs, ng, gp, ok, _, mem, regs, _⟩ := post
  simp only [e, ↓reduceIte] at mem
  have base : TakenInv s s :=
    ⟨rfl, fun _ h => (h rfl).elim, fun _ _ _ _ _ _ =>
      ⟨fun _ _ _ => rfl, id, fun _ => rfl, .inr rfl⟩, fun _ h => h⟩
  have ht : TakenInv s { t with tags := s.tags } := by
    cases hu : alt.update with
    | none => exact takenInv_congr' (e := s) (by simp [mem, hu, applyUpdate]) rfl base
    | some u => exact takenInv_update_at' base cfg ha hu rfl (by simp [mem, hu])
  obtain ⟨x, hx, val, orig⟩ :=
    visible_after_taken ht sep (hFetchFetchTransport.cfgAt_regs_only s t q regs) seen
  have away : OutsideLeafWrite alt.update x := by
    intro u hu i hi
    obtain ⟨_, rd, _⟩ := hAS.walkUpdateIsFlags c (memOf s) (accessOf acc true) va alt u ha hu
    have nf : (accessOf acc true).fetch = false := by unfold accessOf; rw [atom.gpr]; rfl
    rw [hSL.reads_acc_irrel c (memOf s) (accessOf acc true) Release.readAccess va nf] at rd
    exact Ne.symm (sep q va c x cfg hx u.addr rd i hi)
  rw [mem, Std.ExtHashMap.get?_eq_getElem?, applyUpdate_get?_outside _ _ _ _ away] at val
  rw [orig, Std.ExtHashMap.get?_eq_getElem?]
  exact val
theorem atomic_aligned_frame {n : Nat} {va : BitVec 64} {acc : AccessDescriptor}
    {s t sX : State} {cmp op old : BitVec (8*n)} {c : Cfg} {W : Footprint}
    (inv : ExecInvW W sX s) (cfg : cfgAt s va = some c) (atom : Atomic.AtomicAcc acc)
    (ram : DataMemoryBacked s) (sepX : ReadDescDisjoint sX)
    (injX : ReadPAInjOn sX (fun y => y.toNat ∈ (List.range n).map (va.toNat + ·)))
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (aligned : IsAligned__1 va (n : Int) = true) (low : va.toNat + n ≤ 2^55)
    (chunks : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp ∧
        Atomic.DataChunk (applyUpdate c.ee s.mem alt.update) pa n)
    (post : Atomic.AtomicPost c va acc cmp op s old t) :
    (∀ i < n, el0ReadByte? s (va + BitVec.ofNat 64 i) = some (old.extractLsb' (8 * i) 8)) ∧
    let res := Atomic.result acc.modop old cmp op
    ∀ q : BitVec 64, q.toNat < 2^55 → ∀ b, el0ReadByte? t q = some b →
      if res.1 = false ∧ va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + n then
        res.2.extractLsb' (8 * (q.toNat - va.toNat)) 8 = b
      else el0ReadByte? s q = some b := by
  obtain ⟨ds, inj⟩ := IsaWitness.Cycle.Proof.User.Translation.read_map_call inv
  have sep := ds sepX
  have lanes := atomic_lanes width aligned cfg atom
  constructor
  · refine atomicOld_bytes cfg atom.gpr sep post ?_
    intro alt ha pa a g p ok i hi
    obtain ⟨_, _, _, _, eq, chunk⟩ := chunks alt ha
    rw [ok] at eq
    cases eq
    exact ⟨chunk.1 i hi, (lanes alt ha _ _ _ _ ok i hi).2⟩
  intro res q hq b seen
  cases e : res with
  | mk failed v =>
    change Atomic.result acc.modop old cmp op = _ at e
    cases failed with
    | false =>
      simpa only [true_and] using
        atomicSuccess_frame cfg atom ram sep (inj _ injX) low lanes post e q hq b seen
    | true =>
      simp only [Bool.true_eq_false, false_and, ↓reduceIte]
      exact atomic_mismatch_frame inv cfg atom sepX post (by rw [e]) q hq b seen

end IsaWitness.Release.Instruction.Atomic
