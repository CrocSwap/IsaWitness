module
public import IsaWitness.Forms.Branch.Table0
public import IsaWitness.Forms.Sve.Table0
public import IsaWitness.Forms.System.Table0
public import IsaWitness.Forms.Kit.CallArgs.Table

/-! Consolidated `callArgs_ok` for Branch, System, and Sve (D906 cheap shape). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Exception
open IsaWitness.Std.Cycle.Proof IsaWitness.Forms.Kit.CallArgs.Rules
open IsaWitness.Forms.Kit.CallArgs.Walk
public section

private theorem hlt_mark_finish (bti : Bool) :
    CA (fun r => True ∧ Forms.System.HaltControl.allowed r = true)
      (Forms.System.markCompatible bti Forms.System.HaltControl.finish) := by
  have hhde : ∀ r, Forms.System.HaltControl.allowed r = true → callHde r = true :=
    fun r h => (Bool.and_eq_true _ _ |>.mp h).1
  cases bti
  · exact ca_call (fun s hs => cq_haltInstruction s (hhde s.regs hs.2)) fun _ => ca_done
  · exact ca_setRegs (ca_call
      (fun s ⟨s0, hs0, hr⟩ => cq_haltInstruction s (by rw [hr]; exact hhde s0.regs hs0.2))
      fun _ => ca_done)

theorem Forms.System.Hlt.hlt_prog_ca0 (bti : Bool) :
    CA0 (Forms.System.HaltControl.prog bti) := by
  unfold Forms.System.HaltControl.prog
  refine ca0_of_ca (ca_skip (ca_test_regs (hlt_mark_finish bti) ?_))
  ca_walk

ca_rule Forms.System.HaltControl.prog Forms.System.Hlt.hlt_prog_ca0

private theorem hint_kind_ok (crm : BitVec 4) (op2 : BitVec 3) (op : Model.SystemHintOp)
    (h : Forms.System.Hint.kind crm op2 = .call op) :
    op ≠ .SystemHintOp_WFET ∧ op ≠ .SystemHintOp_WFIT := by
  unfold Forms.System.Hint.kind at h
  split at h <;> cases h <;> exact ⟨(fun hc => nomatch hc), (fun hc => nomatch hc)⟩

theorem Forms.System.Hint.body_ca0 (bti : Bool) (x : Forms.System.Hint.Fields) :
    CA0 (Forms.System.Hint.body bti x) := by
  unfold Forms.System.Hint.body
  cases hk : Forms.System.Hint.kind x.CRm x.op2 with
  | nop => ca_walk
  | call op =>
    have ⟨h1, h2⟩ := hint_kind_ok x.CRm x.op2 op hk
    exact eodW bti (call (fun s => cq_hint_ne s op h1 h2) fun _ => done)
  | feat _ => ca_walk
  | see _ => ca_walk
  | unalloc => ca_walk

ca_rule Forms.System.Hint.body Forms.System.Hint.body_ca0

private theorem sve_trap_kind_ok (kind : Model.Exception)
    (hk : kind = .Exception_SMEAccessTrap ∨ kind = .Exception_SVEAccessTrap)
    (code : BitVec 25) (seed : Model.ExceptionRecord) (sp : Model.PASpace) (pa : BitVec 56) :
    let r0 : Model.ExceptionRecord :=
      have __src := SimdAccess.smTrapRecord seed sp pa
      { exceptype := kind, syndrome := code, syndrome2 := __src.syndrome2,
        paddress := __src.paddress, vaddress := __src.vaddress, ipavalid := __src.ipavalid,
        pavalid := __src.pavalid, NS := __src.NS, ipaddress := __src.ipaddress,
        trappedsyscallinst := __src.trappedsyscallinst }
    EntryLivenessKindExt r0.exceptype ∧ r0.pavalid = false ∧
      Exception.reportsFar r0.exceptype = false ∧
      (ExceptionClass.ofException r0.exceptype).writesFar = false := by
  cases hk with
  | inl h => subst h; dsimp only; exact ⟨Or.inr (Or.inr (Or.inl rfl)), rfl, by decide, by decide⟩
  | inr h => subst h; dsimp only; exact ⟨Or.inr (Or.inl rfl), rfl, by decide, by decide⟩

private theorem sve_enterTrap_el1 (kind : Model.Exception)
    (hk : kind = .Exception_SMEAccessTrap ∨ kind = .Exception_SVEAccessTrap) (code : BitVec 25) :
    CA0 (SveAccess.enterTrap kind code Model.EL1) := by
  unfold SveAccess.enterTrap
  refine choose fun seed => choose fun sp => choose fun pa =>
    call (fun _ => ⟨fun _ => Or.inl ⟨Or.inl rfl, sve_trap_kind_ok kind hk code seed sp pa⟩,
      trivial⟩) (fun _ => done)

private theorem sve_enterTrap_el2 {G : Model.Regs → Prop}
    (h : ∀ r, G r → IsaWitness.Std.SimdAccess.el2At r = true)
    (kind : Model.Exception)
    (hk : kind = .Exception_SMEAccessTrap ∨ kind = .Exception_SVEAccessTrap) (code : BitVec 25) :
    CA G (SveAccess.enterTrap kind code Model.EL2) := by
  unfold SveAccess.enterTrap
  refine ca_choose fun seed => ca_choose fun sp => ca_choose fun pa =>
    ca_call (fun s hs => ⟨fun _ => Or.inl ⟨Or.inr ⟨rfl, h s.regs hs⟩,
      sve_trap_kind_ok kind hk code seed sp pa⟩, trivial⟩) fun _ => ca_done

private theorem sve_enterTrap_el3 {G : Model.Regs → Prop}
    (h : ∀ r, G r → EL3VecTrap r) (kind : Model.Exception)
    (hk : kind = .Exception_SMEAccessTrap ∨ kind = .Exception_SVEAccessTrap) (code : BitVec 25) :
    CA G (SveAccess.enterTrap kind code Model.EL3) := by
  unfold SveAccess.enterTrap
  refine ca_choose fun seed => ca_choose fun sp => ca_choose fun pa =>
    ca_call (fun s hs => ⟨fun _ => Or.inr (Or.inl ⟨rfl, Or.inl (h s.regs hs),
      sve_trap_kind_ok kind hk code seed sp pa⟩), trivial⟩) fun _ => ca_done

private theorem sve_routeTrap_el1 (kind : Model.Exception)
    (hk : kind = .Exception_SMEAccessTrap ∨ kind = .Exception_SVEAccessTrap) (code : BitVec 25) :
    CA0 (SveAccess.routeTrap kind code Model.EL1) := by
  unfold SveAccess.routeTrap
  simp only [↓reduceIte]
  refine ca0_of_ca (askEL2_guard ?_ (ca_of_ca0 (sve_enterTrap_el1 kind hk code)))
  simp only [↓reduceIte]
  exact testRegs_guard (sve_enterTrap_el2 (fun _ hr => hr.1.2) kind hk code)
    (ca_of_ca0 (sve_enterTrap_el1 kind hk code))

private theorem sve_checkVectorEL3_ca0 (stream : Bool) {p : Prog} (hp : CA0 p) :
    CA0 (SveAccess.checkVectorEL3 stream p) := by
  unfold SveAccess.checkVectorEL3
  refine ca0_of_ca (testRegs_guard ?_ ?_)
  · cases stream
    · refine testRegs_guard ca_raise ?_
      change CA _ (SveAccess.enterTrap _ _ _)
      refine sve_enterTrap_el3 (fun r hr => ?_) _ (Or.inr rfl) _
      have ⟨h3, hb⟩ := Bool.and_eq_true _ _ |>.mp hr.1.2
      exact Bool.and_eq_true _ _ |>.mpr ⟨h3, Bool.or_eq_true _ _ |>.mpr (Or.inl hb)⟩
    · change CA _ (SveAccess.enterTrap _ _ _)
      refine sve_enterTrap_el3 (fun r hr => ?_) _ (Or.inl rfl) _
      have ⟨h3, hb⟩ := Bool.and_eq_true _ _ |>.mp hr.2
      exact Bool.and_eq_true _ _ |>.mpr ⟨h3, Bool.or_eq_true _ _ |>.mpr (Or.inr hb)⟩
  · cases stream
    · exact ca_of_ca0 (checkEL3 hp)
    · exact testRegs_guard (fpTrap_el3 (fun _ hr => hr.2)) (ca_of_ca0 hp)

private theorem sve_checkVectorEL2_ca0 (stream : Bool) {p : Prog} (hp : CA0 p) :
    CA0 (SveAccess.checkVectorEL2 stream p) := by
  unfold SveAccess.checkVectorEL2
  refine ca0_of_ca (askEL2_guard ?_ (ca_of_ca0 (sve_checkVectorEL3_ca0 stream hp)))
  simp only [↓reduceIte]
  refine testRegs_guard ?_ ?_
  · cases stream
    · change CA _ (SveAccess.enterTrap _ _ _)
      exact sve_enterTrap_el2 (fun _ hr => hr.1.2) _ (Or.inr rfl) _
    · change CA _ (SveAccess.enterTrap _ _ _)
      exact sve_enterTrap_el2 (fun _ hr => hr.1.2) _ (Or.inl rfl) _
  · exact testRegs_guard
      (testRegs_guard (fpTrap_el2 (fun _ hr => hr.1.1.1.2))
        (ca_of_ca0 (sve_checkVectorEL3_ca0 stream hp)))
      (testRegs_guard (fpTrap_el2 (fun _ hr => hr.1.1.1.2))
        (ca_of_ca0 (sve_checkVectorEL3_ca0 stream hp)))

private theorem sve_checkVectorMode_ca0 (stream : Bool) {p : Prog} (hp : CA0 p) :
    CA0 (SveAccess.checkVectorMode stream p) := by
  unfold SveAccess.checkVectorMode
  refine bump (askHost fun host => ?_)
  cases host
  · refine ca0_of_ca (testRegs_guard ?_ ?_)
    · cases stream
      · exact ca_of_ca0 (sve_routeTrap_el1 _ (Or.inr rfl) _)
      · exact ca_of_ca0 (sve_routeTrap_el1 _ (Or.inl rfl) _)
    · exact testRegs_guard (ca_of_ca0 fpTrap_el1)
        (ca_of_ca0 (sve_checkVectorEL2_ca0 stream hp))
  · exact sve_checkVectorEL2_ca0 stream hp

theorem SveAccess.checkSVE_ca0 {p : Prog} (hp : CA0 p) : CA0 (SveAccess.checkSVE p) := by
  unfold SveAccess.checkSVE
  exact ca0_of_ca (testRegs_guard (ca_of_ca0 (sve_checkVectorMode_ca0 true hp))
    (testRegs_guard
      (ca_of_ca0 (sve_checkVectorMode_ca0 true (sve_routeTrap_el1 _ (Or.inl rfl) _)))
      (ca_of_ca0 (sve_checkVectorMode_ca0 false hp))))

ca_rule SveAccess.checkSVE SveAccess.checkSVE_ca0

theorem Forms.Branch.B.callArgs_ok :
    Forms.Branch.B.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Branch.RETA.callArgs_ok :
    Forms.Branch.RETA.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Branch.BL.callArgs_ok :
    Forms.Branch.BL.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Branch.BLRA.callArgs_ok :
    Forms.Branch.BLRA.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Branch.TBNZ.callArgs_ok :
    Forms.Branch.TBNZ.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Branch.CBNZ.callArgs_ok :
    Forms.Branch.CBNZ.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Branch.BR.callArgs_ok :
    Forms.Branch.BR.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Branch.CBZ.callArgs_ok :
    Forms.Branch.CBZ.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Branch.BCond.callArgs_ok :
    Forms.Branch.BCond.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Branch.RET.callArgs_ok :
    Forms.Branch.RET.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Branch.TBZ.callArgs_ok :
    Forms.Branch.TBZ.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Branch.BRA.callArgs_ok :
    Forms.Branch.BRA.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Branch.BCCond.callArgs_ok :
    Forms.Branch.BCCond.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Branch.BLR.callArgs_ok :
    Forms.Branch.BLR.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.System.PacibHint.callArgs_ok :
    Forms.System.PacibHint.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.System.Autib.callArgs_ok :
    Forms.System.Autib.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.System.Wfe.callArgs_ok :
    Forms.System.Wfe.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.System.Isb.callArgs_ok :
    Forms.System.Isb.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.System.PaciaHint.callArgs_ok :
    Forms.System.PaciaHint.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.System.Esb.callArgs_ok :
    Forms.System.Esb.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.System.Sevl.callArgs_ok :
    Forms.System.Sevl.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.System.Hlt.callArgs_ok :
    Forms.System.Hlt.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.System.Autia.callArgs_ok :
    Forms.System.Autia.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.System.Wfi.callArgs_ok :
    Forms.System.Wfi.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.System.Chkfeat.callArgs_ok :
    Forms.System.Chkfeat.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.System.Hint.callArgs_ok :
    Forms.System.Hint.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.System.Csdb.callArgs_ok :
    Forms.System.Csdb.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.System.Dsb.callArgs_ok :
    Forms.System.Dsb.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.System.DsbNxs.callArgs_ok :
    Forms.System.DsbNxs.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.System.XpacHint.callArgs_ok :
    Forms.System.XpacHint.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

theorem Forms.Sve.Cntd.callArgs_ok :
    Forms.Sve.Cntd.data.AllProgs
      (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  ca_walk

end
end IsaWitness.Forms.Impl
