/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Cat.AArch64
public import IsaWitness.Std.MemModel.RelLemmas

@[expose] public section
namespace IsaWitness.Std.MemModel.Marks
open Cat
set_option autoImplicit false
variable {E : Type} (v : Variant) (x : CandidateExec E)

/-- Set the two marks independently on each event. -/
def readMarks (m s : E → Bool) : CandidateExec E :=
  { x with ev := fun i => { x.ev i with dropsReadHazard := m i, isScalableRead := s i } }

/-- Replace just the read hazard mark at each event. -/
def sveMarks (m : E → Bool) : CandidateExec E :=
  { x with ev := fun i => { x.ev i with dropsReadHazard := m i } }

def eraseSve := sveMarks x (fun _ => false)

private theorem keep {r : Rel E} : Included r r := fun _ _ h => h

private def ordinary (y : CandidateExec E) :=
  rIdOn (sDiff (sInter y.Exp y.R) (y.setOf Event.dropsReadHazard))

private theorem hazard (m : E → Bool)
    (h : ∀ i, x.R i → (x.ev i).dropsReadHazard = true → m i = true) :
    Included (expHazOb v (sveMarks x m)) (expHazOb v x) := by
  have test : Included (ordinary (sveMarks x m)) (ordinary x) :=
    fun i _ e => ⟨e.1, e.2.1, fun a => e.2.2 (h i e.2.1.2 a)⟩
  exact rComp_mono (rComp_mono (rComp_mono (rComp_mono (rComp_mono (rComp_mono
    (rComp_mono (rComp_mono test keep) test) keep) keep) keep) keep) keep) keep

private theorem grow {r s : Rel E} (h : Included r s) : Included (rPlus r) (rPlus s) :=
  fun _ _ => TransGen.mono h

private theorem localSub (m s : E → Bool)
    (h : ∀ i, x.R i → (x.ev i).isScalableRead = true → s i = true) :
    Included (localHwReqs v (readMarks x m s)) (localHwReqs v x) := by
  have a : Included (orderedAddrDep v (readMarks x m s)) (orderedAddrDep v x) := by
    refine rComp_mono ?_ keep
    intro i j e
    exact ⟨e.1, fun p => e.2 ⟨⟨p.1.1, h i p.1.1 p.1.2⟩, ⟨p.2.1, h j p.2.1 p.2.2⟩⟩⟩
  have d : Included (dob v (readMarks x m s)) (dob v x) := by
    have path := rComp_mono (rComp_mono (rComp_mono a
      (keep (r := rIdOn (sInter x.Exp x.M)))) (keep (r := x.po)))
      (keep (r := rIdOn (sInter x.Exp x.W)))
    exact rUnion_mono (rUnion_mono (rUnion_mono a keep) (rUnion_mono keep path))
      (rUnion_mono (rUnion_mono (rComp_mono (rComp_mono (rComp_mono a keep) keep) keep) keep) keep)
  have l : Included (lob v (readMarks x m s)) (lob v x) :=
    grow (rUnion_mono keep
      (rUnion_mono (rUnion_mono keep (rUnion_mono d keep)) keep))
  exact grow (rUnion_mono l (rComp_mono (rComp_mono keep l) keep))

/-- Adding either kind of mark on reads preserves consistency for every variant. -/
theorem both_more (m s : E → Bool)
    (hm : ∀ i, x.R i → (x.ev i).dropsReadHazard = true → m i = true)
    (hs : ∀ i, x.R i → (x.ev i).isScalableRead = true → s i = true)
    (hc : Consistent v x) : Consistent v (readMarks x m s) := by
  have sub : Included (ob v (readMarks x m s)) (ob v x) := by
    intro a b e
    exact TransGen.mono (rUnion_mono (rUnion_mono (localSub v x m s hs) (hazard v x m hm)) keep) e
  exact ⟨irrefl_of_included sub hc.external, hc.coRW, hc.coWM, hc.atomic⟩

def eraseBoth := readMarks x (fun _ => false) (fun _ => false)

/-- Erasing both marks can only strengthen the model. -/
theorem both_weaker (hc : Consistent v (eraseBoth x)) : Consistent v x :=
  both_more v (eraseBoth x) (fun i => (x.ev i).dropsReadHazard) (fun i => (x.ev i).isScalableRead)
    (fun _ _ e => Bool.noConfusion e) (fun _ _ e => Bool.noConfusion e) hc

/-- Without marked reads both models accept exactly the same executions. -/
theorem both_iff (h : ∀ i, x.R i →
    (x.ev i).dropsReadHazard = false ∧ (x.ev i).isScalableRead = false) :
    Consistent v (eraseBoth x) ↔ Consistent v x :=
  ⟨both_weaker v x, both_more v x (fun _ => false) (fun _ => false)
    (fun i r a => (h i r).1.symm.trans a) (fun i r a => (h i r).2.symm.trans a)⟩

/-- Adding marks to any reads preserves consistency for every variant. -/
theorem sve_more (m : E → Bool)
    (h : ∀ i, x.R i → (x.ev i).dropsReadHazard = true → m i = true)
    (hc : Consistent v x) : Consistent v (sveMarks x m) :=
  both_more v x m (fun i => (x.ev i).isScalableRead) h (fun _ _ a => a) hc

/-- Consistency with the hazard marks erased implies consistency with the actual marks. -/
theorem sve_weaker (hc : Consistent v (eraseSve x)) : Consistent v x :=
  sve_more v (eraseSve x) (fun i => (x.ev i).dropsReadHazard)
    (fun _ _ e => Bool.noConfusion e) hc

/-- With no hazard marks on reads the two consistency predicates agree. -/
theorem sve_iff (h : ∀ i, x.R i → (x.ev i).dropsReadHazard = false) :
    Consistent v (eraseSve x) ↔ Consistent v x :=
  ⟨sve_weaker v x, sve_more v x (fun _ => false) fun i r a => (h i r).symm.trans a⟩

/-- Replace only the write hazard mark at each event. -/
def writeMarks (m : E → Bool) : CandidateExec E :=
  { x with ev := fun i => { x.ev i with dropsWriteHazard := m i } }

def eraseWrites := writeMarks x (fun _ => false)

private def finalWrite (y : CandidateExec E) :=
  rIdOn (sDiff (sInter y.Exp y.W) (y.setOf Event.dropsWriteHazard))

theorem writeHazardSub (m : E → Bool)
    (h : ∀ i, x.W i → (x.ev i).dropsWriteHazard = true → m i = true) :
    Included (expHazOb v (writeMarks x m)) (expHazOb v x) := by
  have test : Included (finalWrite (writeMarks x m)) (finalWrite x) :=
    fun i _ e => ⟨e.1, e.2.1, fun a => e.2.2 (h i e.2.1.2 a)⟩
  exact rComp_mono keep test

theorem write_more (m : E → Bool)
    (h : ∀ i, x.W i → (x.ev i).dropsWriteHazard = true → m i = true)
    (hc : Consistent v x) : Consistent v (writeMarks x m) := by
  have sub : Included (ob v (writeMarks x m)) (ob v x) :=
    grow (rUnion_mono (rUnion_mono keep (writeHazardSub v x m h)) keep)
  exact ⟨irrefl_of_included sub hc.external, hc.coRW, hc.coWM, hc.atomic⟩

theorem write_weaker (hc : Consistent v (eraseWrites x)) : Consistent v x :=
  write_more v (eraseWrites x) (fun i => (x.ev i).dropsWriteHazard)
    (fun _ _ e => Bool.noConfusion e) hc

theorem write_iff (h : ∀ i, x.W i → (x.ev i).dropsWriteHazard = false) :
    Consistent v (eraseWrites x) ↔ Consistent v x :=
  ⟨write_weaker v x, write_more v x (fun _ => false) fun i w a => (h i w).symm.trans a⟩

/-- Erase both SVE read marks and the SVE write mark, preserving the NT bit. -/
def eraseAll := eraseBoth (eraseWrites x)

theorem all_weaker (hc : Consistent v (eraseAll x)) : Consistent v x :=
  write_weaker v x (both_weaker v (eraseWrites x) hc)

theorem all_iff (hr : ∀ i, x.R i →
    (x.ev i).dropsReadHazard = false ∧ (x.ev i).isScalableRead = false)
    (hw : ∀ i, x.W i → (x.ev i).dropsWriteHazard = false) :
    Consistent v (eraseAll x) ↔ Consistent v x :=
  (both_iff v (eraseWrites x) hr).trans (write_iff v x hw)

end IsaWitness.Std.MemModel.Marks
