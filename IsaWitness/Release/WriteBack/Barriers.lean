/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.WriteBack.Runs
public section
open IsaWitness.Std.MemModel
namespace IsaWitness.Release.WriteBack
open Conformance CatEmbed
variable {v : Variant} {R : HwRunTrace} {thr : Nat → Nat} {bars : Nat → List BarrierKind}

@[expose] def BlocksAtAtomicMTBW (v : Variant) (R : HwRunTrace) (bars : Nat → List BarrierKind)
    {w : RunEvB R bars → Prop} (x : CandidateExec (Ev w)) :=
  Irreflexive (rPlus (rUnion (Cat.ob v x) (onRoot (atomicBoundaryOrderMTB R bars))))

@[expose] def BlocksAtAtomicMTW (v : Variant) (R : HwRunTrace)
    {w : RunEv R → Prop} (x : CandidateExec (Ev w)) :=
  Irreflexive (rPlus (rUnion (Cat.ob v x) (onRoot (atomicBoundaryOrderMT R))))
variable {facts : Failures (RunEv R)}
variable {wbB : RunEvB R bars → Prop} {exB : CandidateExec (WriteBack.Ev wbB)}

/-- `RunEvB.mem` on graphs with write-backs. -/
@[expose] def memW (wbB : RunEvB R bars → Prop) :
    WriteBack.Ev (fun e : RunEv R => wbB (.mem e)) → WriteBack.Ev wbB
  | .log e => .log (.mem e)
  | .back r h => .back (.mem r) h

theorem memW_inj (a c : WriteBack.Ev (fun e : RunEv R => wbB (.mem e)))
    (h : memW wbB a = memW wbB c) : a = c := by
  cases a with
  | log a =>
    cases c with
    | log c =>
      have h' : (WriteBack.Ev.log (RunEvB.mem a) : WriteBack.Ev wbB) = .log (.mem c) := h
      injection h' with h'
      injection h' with h'
      subst h'; rfl
    | back s hs =>
      have h' : (WriteBack.Ev.log (RunEvB.mem a) : WriteBack.Ev wbB) = .back (.mem s) hs := h
      exact nomatch h'
  | back r hw =>
    cases c with
    | log c =>
      have h' : (WriteBack.Ev.back (RunEvB.mem r) hw : WriteBack.Ev wbB) = .log (.mem c) := h
      exact nomatch h'
    | back s hs =>
      have h' : (WriteBack.Ev.back (RunEvB.mem r) hw : WriteBack.Ev wbB) = .back (.mem s) hs := h
      injection h' with h'
      injection h' with h'
      subst h'; rfl

theorem memW_embedding (hr : WriteBack.Realizes v (bar R thr bars) (barFacts facts) wbB exB) :
    Embedding (memW wbB) exB where
  inj := memW_inj
  cover := by
    intro e
    cases e with
    | log e =>
      cases e with
      | mem a => exact .inl ⟨.log a, rfl⟩
      | bar i k =>
        have hk : ∃ b, (exB.ev (.log (.bar i k))).kind = .barrier b := by
          rw [hr.ev]; exact ⟨_, rfl⟩
        obtain ⟨b, hk⟩ := hk
        refine .inr ⟨?_, ?_, ?_, ?_⟩
        · simp [CandidateExec.W, CandidateExec.setOf, Event.isW, hk]
        · simp [CandidateExec.R, CandidateExec.setOf, Event.isR, hk]
        · simp [CandidateExec.Wreg, CandidateExec.setOf, Event.isWreg, hk]
        · intro x h
          rw [hr.lxsx] at h
          cases x with
          | log x => cases x <;> exact h
          | back _ _ => exact h
    | back e h =>
      cases e with
      | mem a => exact .inl ⟨.back a h, rfl⟩
      | bar i k =>
        exfalso
        have hR := (hr.failed _ h).1
        simp [CandidateExec.R, CandidateExec.setOf, bar, runBaseEvB, Event.isR] at hR

/-- **Restriction to byte events, with write-backs.** Barrier events never write back. -/
theorem restrictW (hr : WriteBack.Realizes v (bar R thr bars) (barFacts facts) wbB exB)
    (hc : Cat.Consistent v exB) (hb : BlocksAtAtomicMTBW v R bars exB) :
    WriteBack.Realizes v (mt R thr) facts (fun e => wbB (.mem e)) (pull exB (memW wbB)) ∧
      Cat.Consistent v (pull exB (memW wbB)) ∧
      BlocksAtAtomicMTW v R (pull exB (memW wbB)) := by
  have hE := memW_embedding hr
  have hwf := hr.wf
  have hmem : ∀ a c : RunEv R, (RunEvB.mem a : RunEvB R bars) = .mem c ↔ a = c :=
    fun a c => ⟨fun h => RunEvB.mem.inj h, fun h => congrArg _ h⟩
  refine ⟨?_, consistent_pull hE hwf hc, ?_⟩
  · exact
      { failed := fun r h =>
          ⟨(hr.failed _ h).1, (hr.failed _ h).2.1, fun w hw => (hr.failed _ h).2.2 (.mem w) hw⟩
        whole := fun r h =>
          ⟨(hr.whole (.mem r) h).1, fun s eq => (hr.whole (.mem r) h).2 (.mem s) eq⟩
        packed := by
          intro r h a p e
          obtain ⟨l,u,t⟩ := hr.packed (.mem r) h (.mem a) p e
          refine ⟨l, ?_, fun i q => (t (.mem i) q).imp id
            (fun k => ⟨k.1,k.2.imp (hmem i a).mp id⟩)⟩
          intro i q
          exact (u (.mem i) q).imp (hmem i r).mp id
        ev := by
          funext a
          cases a with
          | log a => show exB.ev (.log (.mem a)) = _; rw [hr.ev]; rfl
          | back r h => show exB.ev (.back (.mem r) h) = _; rw [hr.ev]; rfl
        po := by
          funext a c
          cases a with
          | log a =>
            cases c with
            | log c => show exB.po (.log (.mem a)) (.log (.mem c)) = _; rw [hr.po]; rfl
            | back s hs =>
              show exB.po (.log (.mem a)) (.back (.mem s) hs) = _
              rw [hr.po]
              exact propext (or_congr (hmem a s) Iff.rfl)
          | back r hw =>
            cases c with
            | log c => show exB.po (.back (.mem r) hw) (.log (.mem c)) = _; rw [hr.po]; rfl
            | back s hs =>
              show exB.po (.back (.mem r) hw) (.back (.mem s) hs) = _; rw [hr.po]; rfl
        rmw := by
          funext a c
          cases a with
          | log a =>
            cases c with
            | log c => show exB.rmw (.log (.mem a)) (.log (.mem c)) = _; rw [hr.rmw]; rfl
            | back s hs =>
              show exB.rmw (.log (.mem a)) (.back (.mem s) hs) = _
              rw [hr.rmw]
              exact propext (hmem a s)
          | back r hw => show exB.rmw (.back (.mem r) hw) _ = _; rw [hr.rmw]; rfl
        amo := by
          funext a c
          cases a with
          | log a =>
            cases c with
            | log c => show exB.amo (.log (.mem a)) (.log (.mem c)) = _; rw [hr.amo]; rfl
            | back s hs =>
              show exB.amo (.log (.mem a)) (.back (.mem s) hs) = _
              rw [hr.amo]
              exact propext (hmem a s)
          | back r hw => show exB.amo (.back (.mem r) hw) _ = _; rw [hr.amo]; rfl
        lxsx := by
          funext a c
          show exB.lxsx (memW wbB a) (memW wbB c) = _
          rw [hr.lxsx]; cases a <;> cases c <;> rfl
        sm := by
          funext a c
          show exB.sm (memW wbB a) (memW wbB c) = _
          rw [hr.sm]; cases a <;> cases c <;> rfl
        iicoData := by
          funext a c
          show exB.iicoData (memW wbB a) (memW wbB c) = _
          rw [hr.iicoData]; cases a <;> cases c <;> rfl
        iicoCtrl := by
          funext a c
          show exB.iicoCtrl (memW wbB a) (memW wbB c) = _
          rw [hr.iicoCtrl]; cases a <;> cases c <;> rfl
        iicoOrder := by
          funext a c
          show exB.iicoOrder (memW wbB a) (memW wbB c) = _
          rw [hr.iicoOrder]; cases a <;> cases c <;> rfl
        rf_val := fun w r h => hr.rf_val _ _ h
        rf_total := by
          intro r hR
          obtain ⟨w, hw⟩ := hr.rf_total _ hR
          obtain ⟨w', rfl⟩ := image_of_W hE (hwf.rf_type _ _ hw).1
          exact ⟨w', hw⟩
        co_tid := fun a c h => hr.co_tid _ _ h
        wf :=
          { rf_type := fun w r h => hwf.rf_type _ _ h
            rf_func := fun w1 w2 r h1 h2 => memW_inj _ _ (hwf.rf_func _ _ _ h1 h2)
            co_loc := fun a b h => hwf.co_loc _ _ h
            co_irrefl := fun a h => hwf.co_irrefl _ h
            co_trans := fun a b c h1 h2 => hwf.co_trans _ _ _ h1 h2
            co_total_same_loc := fun a b ha hb hl hne =>
              hwf.co_total_same_loc _ _ ha hb hl fun h => hne (memW_inj _ _ h)
            rmw_type := fun r w h => hwf.rmw_type _ _ h } }
  · have hmemB : ∀ x y : RunEv R, atomicBoundaryOrderMT R x y →
        atomicBoundaryOrderMTB R bars (.mem x) (.mem y) := by
      intro x y h
      cases x with
      | init _ => exact h.elim
      | step i1 e1 =>
        cases y with
        | init _ => exact h.elim
        | step i2 e2 => exact ⟨i1.val, i2.val, rfl, rfl, h.1, h.2⟩
    have hroot : ∀ a : WriteBack.Ev (fun e : RunEv R => wbB (.mem e)),
        (memW wbB a).root = .mem a.root := by
      intro a; cases a <;> rfl
    have hab : Fwd (memW wbB) (WriteBack.onRoot (atomicBoundaryOrderMT R))
        (WriteBack.onRoot (atomicBoundaryOrderMTB R bars)) := by
      show ∀ _ _, _
      intro a c h
      show atomicBoundaryOrderMTB R bars (memW wbB a).root (memW wbB c).root
      rw [hroot, hroot]
      exact hmemB _ _ h
    have hF := fwd_plus (fwd_union (ob_fwd (v := v) hE) hab)
    unfold Fwd at hF
    exact fun a h => hb (memW wbB a) (hF a a h)


/-- One barrier-aware premise also gives the memory-only atomic-boundary premise. -/
theorem bar_mt (h : BarRun v R thr bars facts) :
    Ordered v (mt R thr) facts (atomicBoundaryOrderMT R) := by
  obtain ⟨_,w,x,hr,hc,hb⟩ := h
  exact ⟨_,_,restrictW hr hc hb⟩

end IsaWitness.Release.WriteBack
