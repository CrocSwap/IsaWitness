/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.UserReadAlignProjection

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Mem IsaWitness.Std.Regime

namespace IsaWitness.Release.Instruction.Syndrome
set_option autoImplicit false

/-- Device memory rejects an unaligned data access after the walk. AF and DB updates
may vary, but every alternative has the same alignment fault. -/
theorem deviceAlignment_alts {c : Cfg} {m : PhysMem} {a : Access} {va : BitVec 64}
    {level addr : Nat} {d : BitVec 64} {p : TablePerms}
    (leaf : (translate c m a va).leaf = some (level, addr, d, p))
    (device : (c.attrs a d.toNat).device = true)
    (data : a.fetch = false) (unaligned : a.aligned = false) :
    ∀ alt ∈ (translate c m a va).alts, alt.outcome = .fault .alignment level := by
  unfold translate at leaf ⊢
  split
  · next hg => rw [ite_eq_left hg] at leaf; cases leaf
  · rename_i hg
    rw [ite_eq_right hg] at leaf
    cases h : c.walkFrom m va 4 c.startLevel c.tableBase0 {} with
    | mk reads w =>
      rw [h] at leaf
      cases w with
      | error er => rcases er with ⟨_, _⟩; cases leaf
      | ok v =>
        rcases v with ⟨l, ad, desc, perms⟩
        cases leaf
        simp only [data, device, unaligned, Bool.not_false, Bool.and_self, ↓reduceIte]
        intro alt ha
        obtain ⟨af, _, hm⟩ := List.mem_flatMap.mp ha
        obtain ⟨db, _, rfl⟩ := List.mem_map.mp hm
        rfl

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts]

/-- A single read reaching an unaligned device leaf takes the alignment abort and
saves the faulting PC and user registers. This is the translation path in MemSingle_read. -/
theorem memSingle_read_alignment_projection {x s : State} (h : ExecW x s)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c)
    (kind : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n) (lse : featureAt s.regs .FEAT_LSE2 = true)
    (mte : featureAt s.regs .FEAT_MTE2 = false)
    {level addr : Nat} {d : BitVec 64} {p : TablePerms}
    (unaligned : IsAligned__1 va n = false)
    (leaf : (translate c (memOf s) (accessOf acc false) va).leaf = some (level, addr, d, p))
    (device : (c.attrs (accessOf acc false) d.toNat).device = true) :
    ∃ t, AArch64_MemSingle_read va n acc (IsAligned__1 va n) s =
      .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ projRegs t = projRegs s := by
  rw [unaligned]
  have data : (accessOf acc false).fetch = false := by
    unfold accessOf
    rcases kind with eq | eq <;> rw [eq] <;> rfl
  have faults := deviceAlignment_alts leaf device data rfl
  exact readTranslate_projection h scope kind false
    (fun alt ha => ⟨.alignment, level, faults alt ha⟩) width quantity lse mte

end IsaWitness.Release.Instruction.Syndrome
