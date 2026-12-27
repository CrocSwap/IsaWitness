/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.S3RebuildRDefs
public import IsaWitness.Release.Interface.InstructionBytes
public import IsaWitness.Chip.Interface.CycleData
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Release.Export.Assumptions.Premises
public import IsaWitness.Release.Export.Assumptions.PremisesFacts

public import IsaWitness.Release.Export.S3Rebuild

/-!
# `Release.Export.S3RebuildR`: the S3 rebuild when the next word may not be resident (D2376)

`S3Rebuild.s3Rebuild` asks the next word's code bytes to be resident at `t` (`NextWordFacts.hcode`,
`CodeAtPC`). A user page can be migrated between two cycles, so a card whose invariant must survive
migration cannot supply that. This file rebuilds S3 at `t` without it:

* `fetch_alts_cases`: an EL0 fetch translation with no residual either succeeds with one
  alternative or faults with one `(k, lvl)` on every alternative (proved from `translate`; the only
  mixed case, an executable Device leaf, has the `instrDevice` residual);
* `NextWordFactsR`: `NextWordFacts` with `hcode` replaced by facts that hold at a non-resident
  `t`: the fetch residual is empty, a successful fetch walk reaches backed, non-MMIO bytes
  (conditional on the walk succeeding), and any word the fetch returns is the code word (values
  only, over the FETCH path);
* `s3RebuildR`: either the S3 `Start` at `t` (the fetch succeeds and reads the code word) or the
  faulting start `FaultStart` at `t` (every fetch alternative faults; S3's `.fault` arm).
-/

open IsaWitness.Release.Export.Assumptions (WordPremises357S)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.S3Rebuild (Start)
@[expose] public noncomputable section

open IsaWitness.Release.Export.Assumptions
open IsaWitness.Release.Export.Memory.Translation.Scope357
open IsaWitness.Release.Export.CycleKeepsUserOk
open IsaWitness.Release.Export.S3Rebuild
open IsaWitness.Release.Export.S3Rebuild.Start
open IsaWitness.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export.S3RebuildCfg.CfgCarry
open IsaWitness.Release.Export.WordRunOfCode
open IsaWitness.Release.Instruction.Translation.Scope357
namespace IsaWitness.Release.Export.S3RebuildR
open IsaWitness.Release.Export.CodeFetchView

open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Release
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.Release.Export.CycleKeepsUser IsaWitness.Release.Export.CycleKeepsUserOk
open IsaWitness.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild

set_option autoImplicit false

/-- **The fetch outcome cases.** With no residual, the EL0 fetch translation of `va` either has a
single successful alternative or faults with one `(k, lvl)` on every alternative. -/
theorem fetch_alts_cases (c : Cfg) (m : PhysMem) (va : BitVec 64)
    (hres : (translate c m fetchAccess va).residuals = []) :
    (∃ pa up, okResult (translate c m fetchAccess va) = some (pa, up)) ∨
      ∃ k lvl, ∀ alt ∈ (translate c m fetchAccess va).alts, alt.outcome = .fault k lvl := by
  unfold translate at hres ⊢
  split
  · exact Or.inr ⟨.translation, 0, by simp⟩
  rename_i hne
  split at hres
  · contradiction
  rcases hw : c.walkFrom m va 4 c.startLevel c.tableBase0 {} with
      ⟨reads, ⟨k, l⟩ | ⟨level, a, d, t⟩⟩ <;> simp only [hw] at hres ⊢
  · exact Or.inr ⟨k, l, by simp⟩
  · cases hx : (c.el0Perms t d.toNat).x <;>
      cases hdev : (c.attrs fetchAccess d.toNat).device <;>
      cases hha : c.ha <;> cases hb : d.toNat.testBit 10 <;>
      simp_all [fetchAccess, okResult]

/-- A successful `okResult` is a single successful alternative (from `okResult`'s definition). -/
theorem okResult_alts {r : Result} {pa : Nat} {up : Option LeafUpdate}
    (h : okResult r = some (pa, up)) :
    ∃ attrs nG gp, r.alts = [{ outcome := .ok pa attrs nG gp, update := up }] := by
  unfold okResult at h
  split at h
  · rename_i e
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, _, e⟩
  · cases h

/-- **The word premises from the reads.** If every successful fetch alternative at `u`'s PC reads
`codeWord b0 b1 b2 b3`, the word premises are that word's facts (as `wordRun_of_code`; vacuous when
every alternative faults). -/
theorem wordPrem_of_reads {canon inv : InventoryWitnesses} {u : State} {c : Cfg}
    {acc : AccessDescriptor} {b0 b1 b2 b3 : BitVec 8}
    (hrd : ∀ alt ∈ (translate c (memOf u) (accessOf acc true) u.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        readWordLE (applyUpdate c.ee u.mem alt.update) pa = codeWord b0 b1 b2 b3)
    (hcls : ∃ k, classifyForm (codeWord b0 b1 b2 b3) = some k ∧ (inv k).isSome)
    (hldxp : LdxpOverlap128Word (codeWord b0 b1 b2 b3) = false)
    (himp : ImpDefSysWord (codeWord b0 b1 b2 b3) = false)
    (hesb : EsbWord (codeWord b0 b1 b2 b3) = false)
    (h357 : WordOK357S (codeWord b0 b1 b2 b3))
    (hls : featureAt u.regs .FEAT_LS64 = true → ∀ f ∈ ls64Forms, inv f = none)
    (hcanon : ∀ (f : Form) (w : FormWitness f), inv f = some w → canon f = some w) :
    WordPremises357S canon inv u c acc := by
  obtain ⟨k, hk, hi⟩ := hcls
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, hls, hcanon⟩, ?_⟩
  all_goals
    intro alt ha pa a g p hok
    rw [hrd alt ha pa a g p hok]
  · intro f hf
    rw [hk] at hf
    cases hf
    exact hi
  · rw [hk]; exact nofun
  · exact hldxp
  · exact himp
  · intro h; rw [hesb] at h; cases h
  · exact h357

end IsaWitness.Release.Export.S3RebuildR
