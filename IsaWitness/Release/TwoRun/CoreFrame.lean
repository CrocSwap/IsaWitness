/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.MemReadProof
public import IsaWitness.Release.Export.ReadReadyView
public import IsaWitness.Release.Export.CodeFetchView
public import IsaWitness.ModelIface.Arch.Export.QuietPoll
public import IsaWitness.Forms.Export.TwoRun

/-!
# `Release.TwoRun.CoreFrame`: EL0 views and register facts kept by SEE, GPR and occurrence updates

For the card's per-word invariant obligations (`hsinvSee`, `hsinvX`, `hocc`): the three updates a
shifted-register ALU or `UBFM` word makes besides its result are a `SEE` write (any value), an
`X[d]` write (`writeX64`), and draw-occurrence changes (registers and memory unchanged).
* `el0ReadByte?_congr`, `el0FetchPA?_congr`, `normalLeaf_congr`, `codeAtPC_congr`: the EL0 views
  depend only on `cfgAt` and memory.
* `cfgAt` is kept by each update (`MemReadProof.cfgAt_set_see`, `cfgAt_writeX64`,
  `cfgAt_eq_of_regs_eq`), so the views are (`*_seeSet`, `*_writeX64`, `*_sameRegs`).
* Register-field facts (`BttNotReset`, `EdesrZero`, `QuietPend`, `ProfInv`, `featureAt`,
  `Debug.UserCtx`) are kept by the `SEE` write and the `X[d]` write.
Not a CT0 claim.
-/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open IsaWitness.Release.Export.CodeFetchView (CodeAtPC)
set_option autoImplicit false

/-! ## The views depend only on `cfgAt` and memory -/

section congr
variable {s t : State} (hc : ∀ va, cfgAt t va = cfgAt s va) (hm : t.mem = s.mem)
include hc hm

theorem el0ReadByte?_congr (va : BitVec 64) :
    Translate.el0ReadByte? t va = Translate.el0ReadByte? s va := by
  have hmo : memOf t = memOf s := by unfold memOf; rw [hm]
  simp only [Translate.el0ReadByte?, hc va, hmo, hm]

theorem el0FetchPA?_congr (va : BitVec 64) :
    Translate.el0FetchPA? t va = Translate.el0FetchPA? s va := by
  have hmo : memOf t = memOf s := by unfold memOf; rw [hm]
  simp only [Translate.el0FetchPA?, hc va, hmo]

theorem normalLeaf_congr (x : BitVec 64) : NormalLeaf t x ↔ NormalLeaf s x := by
  have hmo : memOf t = memOf s := by unfold memOf; rw [hm]
  unfold NormalLeaf
  rw [hc x, hmo]

theorem codeAtPC_congr (pc : BitVec 64) (b0 b1 b2 b3 : BitVec 8) :
    CodeAtPC t pc b0 b1 b2 b3 ↔ CodeAtPC s pc b0 b1 b2 b3 := by
  unfold CodeAtPC
  simp only [el0ReadByte?_congr hc hm, el0FetchPA?_congr hc hm]

end congr

/-! ## The three updates keep `cfgAt` and memory -/

theorem cfgAt_seeSet (s : State) (v : Int) :
    ∀ va, cfgAt { s with regs := Register.SEE.set v s.regs } va = cfgAt s va :=
  cfgAt_set_see s v

theorem cfgAt_writeX64' (s : State) (d : BitVec 5) (x : BitVec 64) :
    ∀ va, cfgAt { s with regs := Forms.Impl.Forms.AddSubShift.writeX64 d x s.regs } va =
      cfgAt s va :=
  cfgAt_writeX64 s d x

theorem cfgAt_sameRegs {s t : State} (h : t.regs = s.regs) : ∀ va, cfgAt t va = cfgAt s va :=
  cfgAt_eq_of_regs_eq h

/-! ## Register-field facts -/

theorem writeX64_eq (d : BitVec 5) (x : BitVec 64) (r : Regs) :
    ∃ g, Forms.Impl.Forms.AddSubShift.writeX64 d x r = { r with gpr := g } := by
  unfold Forms.Impl.Forms.AddSubShift.writeX64
  split
  · exact ⟨r.gpr, rfl⟩
  · exact ⟨_, rfl⟩

theorem featureAt_seeSet (v : Int) (r : Regs) (f : Feature) :
    featureAt (Register.SEE.set v r) f = featureAt r f := rfl

theorem featureAt_writeX64 (d : BitVec 5) (x : BitVec 64) (r : Regs) (f : Feature) :
    featureAt (Forms.Impl.Forms.AddSubShift.writeX64 d x r) f = featureAt r f := by
  obtain ⟨g, hg⟩ := writeX64_eq d x r; rw [hg]; rfl

theorem bttNotReset_seeSet (v : Int) (r : Regs) :
    UserView.BttNotReset (Register.SEE.set v r) ↔ UserView.BttNotReset r := Iff.rfl

theorem bttNotReset_writeX64 (d : BitVec 5) (x : BitVec 64) (r : Regs) :
    UserView.BttNotReset (Forms.Impl.Forms.AddSubShift.writeX64 d x r) ↔
      UserView.BttNotReset r := by
  obtain ⟨g, hg⟩ := writeX64_eq d x r; rw [hg]; rfl

theorem edesrZero_seeSet (v : Int) (r : Regs) :
    EdesrZero (Register.SEE.set v r) ↔ EdesrZero r := Iff.rfl

theorem edesrZero_writeX64 (d : BitVec 5) (x : BitVec 64) (r : Regs) :
    EdesrZero (Forms.Impl.Forms.AddSubShift.writeX64 d x r) ↔ EdesrZero r := by
  obtain ⟨g, hg⟩ := writeX64_eq d x r; rw [hg]; rfl

theorem quietPend_seeSet (v : Int) (r : Regs) :
    IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend (Register.SEE.set v r) ↔
      IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend r := Iff.rfl

theorem quietPend_writeX64 (d : BitVec 5) (x : BitVec 64) (r : Regs) :
    IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend
        (Forms.Impl.Forms.AddSubShift.writeX64 d x r) ↔
      IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend r := by
  obtain ⟨g, hg⟩ := writeX64_eq d x r; rw [hg]; rfl

theorem profInv_seeSet (v : Int) (r : Regs) :
    IsaWitness.Forms.TwoRun.ProfInv (Register.SEE.set v r) ↔ IsaWitness.Forms.TwoRun.ProfInv r :=
  Iff.rfl

theorem profInv_writeX64 (d : BitVec 5) (x : BitVec 64) (r : Regs) :
    IsaWitness.Forms.TwoRun.ProfInv (Forms.Impl.Forms.AddSubShift.writeX64 d x r) ↔
      IsaWitness.Forms.TwoRun.ProfInv r := by
  obtain ⟨g, hg⟩ := writeX64_eq d x r; rw [hg]; rfl

theorem userCtx_seeSet (s : State) (v : Int) :
    Debug.UserCtx { s with regs := Register.SEE.set v s.regs } ↔ Debug.UserCtx s :=
  ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

theorem userCtx_writeX64 (s : State) (d : BitVec 5) (x : BitVec 64) :
    Debug.UserCtx { s with regs := Forms.Impl.Forms.AddSubShift.writeX64 d x s.regs } ↔
      Debug.UserCtx s := by
  obtain ⟨g, hg⟩ := writeX64_eq d x s.regs
  rw [hg]
  exact ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

end IsaWitness.Release.TwoRun
