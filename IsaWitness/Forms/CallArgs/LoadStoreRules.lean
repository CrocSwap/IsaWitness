module
public import IsaWitness.Forms.LoadStore.Data0
public import IsaWitness.Forms.LoadStore.Data1
public import IsaWitness.Forms.LoadStore.Data2
public import IsaWitness.Forms.LoadStore.Data3
public import IsaWitness.Forms.LoadStore.Data4
public import IsaWitness.Forms.Kit.CallArgs.Table
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr

/-! `ca_rule` lemmas for LoadStore-specific heads (`ls64Check`, `lsoCheck`, `lsvCheck`,
`setX` under `ReadAccOK`, `ldraTail`). -/

set_option autoImplicit false
namespace IsaWitness.Forms.Impl
open IsaWitness.ModelIface IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Exception
open IsaWitness.Std.Cycle.Proof IsaWitness.Forms.Kit.CallArgs.Rules
open IsaWitness.Forms.Kit.CallArgs.Walk IsaWitness.Forms.Kit.CallArgs.Mem
public section

private theorem hostAt_el2 (r : Model.Regs) (h : SimdAccess.hostAt r = true) :
    IsaWitness.Std.SimdAccess.el2At r = true := by
  unfold SimdAccess.hostAt at h
  exact ((Bool.and_eq_true _ _ |>.mp ((Bool.and_eq_true _ _ |>.mp h).1)).2)

private theorem ls64_rec_ok (r0 : Model.ExceptionRecord)
    (he : r0.exceptype = .Exception_LDST64BTrap) (hp : r0.pavalid = false) :
    EntryLivenessKindExt r0.exceptype ∧ r0.pavalid = false ∧
      Exception.reportsFar r0.exceptype = false ∧
      (ExceptionClass.ofException r0.exceptype).writesFar = false := by
  refine ⟨by rw [he]; exact Or.inr (Or.inr (Or.inr rfl)), hp,
    by rw [he]; decide, by rw [he]; decide⟩

private theorem el_ok_of_ite (hcrx : Model.Regs → Bool)
    (hh : ∀ r, hcrx r = true → IsaWitness.Std.SimdAccess.el2At r = true) (r : Model.Regs) :
    let el := if hcrx r = true then Model.EL2
      else if SimdAccess.hostAt r = true then Model.EL2
      else if (SimdAccess.el2At r && SimdAccess.hcrTge r) = true then Model.EL2 else Model.EL1
    el = 1#2 ∨ (el = 2#2 ∧ IsaWitness.Std.SimdAccess.el2At r = true) := by
  dsimp only
  by_cases h1 : hcrx r = true
  · rw [if_pos h1]; exact Or.inr ⟨rfl, hh r h1⟩
  · rw [if_neg h1]
    by_cases h2 : SimdAccess.hostAt r = true
    · rw [if_pos h2]; exact Or.inr ⟨rfl, hostAt_el2 r h2⟩
    · rw [if_neg h2]
      by_cases h3 : (SimdAccess.el2At r && SimdAccess.hcrTge r) = true
      · rw [if_pos h3]; exact Or.inr ⟨rfl, (Bool.and_eq_true _ _ |>.mp h3).1⟩
      · rw [if_neg h3]; exact Or.inl rfl

theorem LdstKit.ca_ls64Check {G : Model.Regs → Prop} {k : Prog} (hk : CA G k) :
    CA G (LdstKit.ls64Check k) := by
  unfold LdstKit.ls64Check
  refine ca_skip (ca_peek_guard fun p => ?_)
  split
  · unfold LdstKit.ls64TrapProg
    refine ca_choose fun seed => ca_choose fun sp => ca_choose fun pa =>
      ca_call (fun s hs => ?_) fun _ => ca_done
    have hp : p = (LdstKit.ls64Trap s.regs, LdstKit.ls64El s.regs) := hs.2.symm
    have hel : p.snd = 1#2 ∨ (p.snd = 2#2 ∧ IsaWitness.Std.SimdAccess.el2At s.regs = true) := by
      rw [hp]
      exact el_ok_of_ite LdstKit.ls64Hcrx (fun r h =>
        (Bool.and_eq_true _ _ |>.mp ((Bool.and_eq_true _ _ |>.mp h).1)).2) s.regs
    exact ⟨fun _ => Or.inl ⟨hel, ls64_rec_ok _ rfl rfl⟩, trivial⟩
  · exact ca_mono (fun _ h => h.1) hk

theorem LdstKit.ca_lsvCheck {G : Model.Regs → Prop} {k : Prog} (hk : CA G k) :
    CA G (LdstKit.lsvCheck k) := by
  unfold LdstKit.lsvCheck
  refine ca_skip (ca_peek_guard fun p => ?_)
  split
  · unfold LdstKit.lsvTrapProg
    refine ca_choose fun seed => ca_choose fun sp => ca_choose fun pa =>
      ca_call (fun s hs => ?_) fun _ => ca_done
    have hp : p = (LdstKit.lsvTrap s.regs, LdstKit.lsvEl s.regs) := hs.2.symm
    have hel : p.snd = 1#2 ∨ (p.snd = 2#2 ∧ IsaWitness.Std.SimdAccess.el2At s.regs = true) := by
      rw [hp]
      exact el_ok_of_ite LdstKit.lsvHcrx (fun r h =>
        (Bool.and_eq_true _ _ |>.mp ((Bool.and_eq_true _ _ |>.mp h).1)).2) s.regs
    exact ⟨fun _ => Or.inl ⟨hel, ls64_rec_ok _ rfl rfl⟩, trivial⟩
  · exact ca_mono (fun _ h => h.1) hk

theorem LdstKit.ca_lsoCheck {G : Model.Regs → Prop} {k : Prog} (hk : CA G k) :
    CA G (LdstKit.lsoCheck k) := by
  unfold LdstKit.lsoCheck
  refine ca_skip (ca_peek_guard fun p => ?_)
  split
  · split
    · exact ca_raise
    · rename_i htr _
      unfold LdstKit.lsoTrapProg
      refine ca_choose fun seed => ca_choose fun sp => ca_choose fun pa =>
        ca_call (fun s hs => ?_) fun _ => ca_done
      have hp : p = (LdstKit.lsoTrap s.regs, LdstKit.lsoUndef s.regs, LdstKit.lsoEl s.regs) :=
        hs.2.symm
      rw [hp] at htr ⊢
      dsimp only at htr ⊢
      unfold LdstKit.lsoEl
      by_cases hb : LdstKit.lsoTrapB s.regs = true
      · rw [if_pos hb]
        have hel := el_ok_of_ite LdstKit.lsoHcrx (fun r h =>
          (Bool.and_eq_true _ _ |>.mp ((Bool.and_eq_true _ _ |>.mp h).1)).2) s.regs
        exact ⟨fun _ => Or.inl ⟨hel, ls64_rec_ok _ rfl rfl⟩, trivial⟩
      · rw [if_neg hb]
        unfold LdstKit.lsoTrap at htr
        have has0 : (Regime.haveEL s.regs Model.EL3 && LdstKit.scrAS0 s.regs) = true := by
          cases htb : LdstKit.lsoTrapB s.regs
          · simpa [htb] using htr
          · exact False.elim (hb htb)
        exact ⟨fun _ => Or.inr (Or.inl ⟨rfl, Or.inr has0, ls64_rec_ok _ rfl rfl⟩), trivial⟩
  · exact ca_mono (fun _ h => h.1) hk

theorem LdstKit.ca_setX_read {G : Model.Regs → Prop} (Rt : BitVec 5) (v : BitVec 64)
    {acc : Model.AccessDescriptor} {k : Prog}
    (hacc : ∀ r, G r → ReadAccOK r acc) (hk : CA (fun r => ReadAccOK r acc) k) :
    CA G (LdstKit.setX Rt v k) := by
  refine ca_mono hacc ?_
  unfold LdstKit.setX
  refine ca_setRegs (ca_mono (fun r ⟨s, hs, hr⟩ => ?_) hk)
  rw [hr]
  unfold Forms.AddSubShift.writeX64
  split
  · exact hs
  · exact readAccOK_of_accInputs rfl rfl rfl hs

theorem LdstKit.ca_ldraTail [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    {G : Model.Regs → Prop} (Rn Rt : BitVec 5) (offset : BitVec 64)
    (keyA wb wbU : Bool) (acc : Model.AccessDescriptor)
    (hacc : ∀ r, G r → ReadAccOK r acc) :
    CA G (LdstKit.ldraTail Rn Rt offset keyA wb wbU acc) := by
  refine ca_mono hacc ?_
  unfold LdstKit.ldraTail LdstKit.ldraBase LdstKit.ldraAuth LdstKit.spCheckIf
  split <;> refine ca_peek fun b => ?_ <;> cases keyA <;>
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ca_pacAuth_read (fun _ h => h) fun a => ?_
    ca_walk

theorem LdstKit.ExclPairLoad.ca_exclLoadPairProg
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    (acqrel : Bool) (elsz : Nat) (rtU : Bool) (Rn Rt Rt2 : BitVec 5)
    (he : elsz = 32 ∨ elsz = 64) :
    CA0 (LdstKit.ExclPairLoad.exclLoadPairProg acqrel elsz rtU Rn Rt Rt2) := by
  unfold LdstKit.ExclPairLoad.exclLoadPairProg
  refine bump (bump (ca_accExLDSTProg_load fun acc => ?_))
  refine ca_baseProg Rn _ fun addr => ?_
  have hsz : (↑(LdstKit.ExclPairLoad.dbytes (elsz * 2)) : Int) = 1 ∨
      (↑(LdstKit.ExclPairLoad.dbytes (elsz * 2)) : Int) = 2 ∨
      (↑(LdstKit.ExclPairLoad.dbytes (elsz * 2)) : Int) = 4 ∨
      (↑(LdstKit.ExclPairLoad.dbytes (elsz * 2)) : Int) = 8 ∨
      (↑(LdstKit.ExclPairLoad.dbytes (elsz * 2)) : Int) = 16 := by
    rcases he with rfl | rfl
    · exact intBytesOK_8
    · exact intBytesOK_16
  refine ca_setExclusive hsz fun _ => ?_
  have hspe : CA0 (LdstKit.speExtendedTail (LdstKit.ExclPairLoad.exclArBit acqrel) 1#1 0#1 true) :=
    by ca_walk
  split
  · split
    · exact ca_of_ca0 (choose fun _ => by ca_walk)
    · exact ca_of_ca0 (call (fun s => cq_defect s _) fun _ => done)
  · split
    · exact ca_memRead bytesOK_8 fun _ => ca_of_ca0 (by ca_walk)
    · have hreads : CA (fun r => ReadAccOK r acc)
          (Prog.call (fun _ => Call.mem (Mem.Call.read (Model.BitVec.addInt addr 0) 8 acc))
            fun w13 => LdstKit.setX Rt w13
              (Prog.call (fun _ => Call.mem (Mem.Call.read (Model.BitVec.addInt addr 8) 8 acc))
                fun w14 => LdstKit.setX Rt2 w14
                  (LdstKit.speExtendedTail
                    (LdstKit.ExclPairLoad.exclArBit acqrel) 1#1 0#1 true))) :=
        ca_memRead bytesOK_8 fun w13 =>
          LdstKit.ca_setX_read Rt w13 (fun _ h => h)
            (ca_memRead bytesOK_8 fun w14 => ca_of_ca0 (by ca_walk))
      split
      · exact ca_alignAbort_read (fun _ h => h) fun _ => hreads
      · exact hreads

theorem ca_eodW_guard [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    {G : Model.Regs → Prop} (bti : Bool) {p : Prog} (hp : CA G p) :
    CA G (EodCases.eodW bti p) := by
  unfold EodCases.eodW
  cases bti
  · exact hp
  · refine ca_test (ca_mono (fun _ h => h.1) ?_) (ca_mono (fun _ h => h.1) hp)
    unfold EodCases.bteCall
    refine ca_call (fun s _ => cq_bte s _) fun _ => ?_
    refine ca_mono (fun _ ⟨s, t, _, hrun, _⟩ => ?_) ca_false
    have ⟨e, _, he⟩ := (hAE.ae_bte (pcBits s)).err s
    change ArmFull.Functions.AArch64_BranchTargetException (pcBits s) s = .ok () t at hrun
    rw [he] at hrun
    cases hrun

ca_rule LdstKit.ls64Check LdstKit.ca_ls64Check
ca_rule LdstKit.lsvCheck LdstKit.ca_lsvCheck
ca_rule LdstKit.lsoCheck LdstKit.ca_lsoCheck
ca_rule LdstKit.ldraTail LdstKit.ca_ldraTail
ca_rule LdstKit.ExclPairLoad.exclLoadPairProg LdstKit.ExclPairLoad.ca_exclLoadPairProg

private theorem ca_programFrom {G : Model.Regs → Prop} {α : Type}
    (start count : Nat) (step : Nat → α → (α → Prog) → Prog) (accum : α) (next : α → Prog)
    (each : ∀ i a k, (∀ v, CA G (k v)) → CA G (step i a k)) (finish : ∀ a, CA G (next a)) :
    CA G (RangeTransfer.programFrom start count step accum next) := by
  induction count generalizing start accum with
  | zero => exact finish accum
  | succ n ih => exact each start accum _ fun v => ih (start + 1) v

theorem Forms.LoadStore.Ld64b.ca_D [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    (b : Bool) (x : Forms.LoadStore.Ld64b.Fields) :
    CA0 (Forms.LoadStore.Ld64b.D b x) := by
  unfold Forms.LoadStore.Ld64b.D
  refine ca0_of_ca (ca_test_regs
    (c := fun r => featureAt r Model.Feature.FEAT_LS64 && Forms.LoadStore.Ld64b.valid x)
    (ca_eodW_guard b ?_) (ca_eodW_guard b (by ca_walk)))
  unfold LdstKit.ld64Prog LdstKit.accLS64Prog
  exact LdstKit.ca_ls64Check (ca_bump (ca_bump (ca_choose fun _ => ca_skip (ca_peek fun _ =>
    ca_baseProg _ _ fun _ =>
      ca_call (fun s hs => cq_load64B s _ _ (Bool.and_eq_true _ _ |>.mp hs.2).1)
        fun _ => ca_of_ca0 (rangeProgram _ _ _ _
          (fun _ _ _ hk => by
            unfold LdstKit.ld64Lower LdstKit.BigEnd.bigEndProg LdstKit.setX
            exact bump (skip (peek fun _ => setRegs (hk ()))))
          (fun _ => by ca_walk))))))

theorem Forms.LoadStore.St64b.ca_D [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    (b : Bool) (x : Forms.LoadStore.St64b.Fields) :
    CA0 (Forms.LoadStore.St64b.D b x) := by
  unfold Forms.LoadStore.St64b.D
  refine ca0_of_ca (ca_test_regs
    (c := fun r => featureAt r Model.Feature.FEAT_LS64 && Forms.LoadStore.St64b.valid x)
    (ca_eodW_guard b ?_) (ca_eodW_guard b (by ca_walk)))
  unfold LdstKit.st64bProg LdstKit.st64Prog LdstKit.accLS64Prog
  exact LdstKit.ca_ls64Check (ca_choose fun _ => ca_bump (ca_bump (ca_choose fun _ =>
    ca_skip (ca_peek fun _ => ca_rangeTransfer _ _ _ _
      (fun _ _ _ hk => by ca_walk)
      (fun _ => ca_baseProg _ _ fun _ =>
        ca_call (fun s hs => cq_store64B s _ _ _ (Bool.and_eq_true _ _ |>.mp hs.2).1)
          fun _ => ca_of_ca0 (by ca_walk))))))

theorem Forms.LoadStore.St64bv.ca_D [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    (b : Bool) (x : Forms.LoadStore.St64bv.Fields) :
    CA0 (Forms.LoadStore.St64bv.D b x) := by
  unfold Forms.LoadStore.St64bv.D
  refine ca0_of_ca (ca_test_regs
    (c := fun r => featureAt r Model.Feature.FEAT_LS64_V && Forms.LoadStore.St64bv.valid x)
    (ca_eodW_guard b ?_) (ca_eodW_guard b (by ca_walk)))
  unfold LdstKit.stvProg LdstKit.accLS64Prog
  exact LdstKit.ca_lsvCheck (ca_choose fun _ => ca_bump (ca_bump (ca_choose fun _ =>
    ca_skip (ca_peek fun _ => ca_rangeTransfer _ _ _ _
      (fun _ _ _ hk => by ca_walk)
      (fun _ => ca_baseProg _ _ fun _ =>
        ca_call (fun s hs =>
          cq_store64BRet s _ _ _ (Or.inl (Bool.and_eq_true _ _ |>.mp hs.2).1))
          fun _ => ca_of_ca0 (by ca_walk))))))

theorem Forms.LoadStore.St64bv0.ca_D [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    (b : Bool) (x : Forms.LoadStore.St64bv0.Fields) :
    CA0 (Forms.LoadStore.St64bv0.D b x) := by
  unfold Forms.LoadStore.St64bv0.D
  refine ca0_of_ca (ca_test_regs
    (c := fun r => featureAt r Model.Feature.FEAT_LS64_ACCDATA && Forms.LoadStore.St64bv0.valid x)
    (ca_eodW_guard b ?_) (ca_eodW_guard b (by ca_walk)))
  unfold LdstKit.stvoProg LdstKit.accLS64Prog LdstKit.BigEnd.bigEndProg
  exact LdstKit.ca_lsoCheck (ca_choose fun _ => ca_bump (ca_choose fun _ =>
    ca_choose fun _ => ca_skip (ca_peek fun _ => ca_peek fun _ => ca_peek fun _ =>
      ca_bump (ca_skip (ca_peek fun _ => ca_programFrom _ _ _ _ _
        (fun _ _ _ hk => by ca_walk)
        (fun _ => ca_baseProg _ _ fun _ =>
          ca_call (fun s hs =>
            cq_store64BRet s _ _ _ (Or.inr (Bool.and_eq_true _ _ |>.mp hs.2).1))
            fun _ => ca_of_ca0 (by ca_walk)))))))

ca_rule Forms.LoadStore.Ld64b.D Forms.LoadStore.Ld64b.ca_D
ca_rule Forms.LoadStore.St64b.D Forms.LoadStore.St64b.ca_D
ca_rule Forms.LoadStore.St64bv.D Forms.LoadStore.St64bv.ca_D
ca_rule Forms.LoadStore.St64bv0.D Forms.LoadStore.St64bv0.ca_D

end
end IsaWitness.Forms.Impl
