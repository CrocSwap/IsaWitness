/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.WrapReadBrb
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.AutoGenRead

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Exception
open IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.ModelIface.Step.SysReg.Projected
open IsaWitness.ModelIface.Step.SysReg.Projected.WrapWrite

namespace IsaWitness.ModelIface.Step.SysReg.Projected.WrapRead
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
  [hFC : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
  [hCfg : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [hCfg : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [hES : IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [h03A : IsaWitness.ModelIface.Step.S3SysRegW.Facts03A]
  [h03B : IsaWitness.ModelIface.Step.S3SysRegW.Facts03B]

/-! ## `SHA256hash` & `genRandomNum` preserve `ExecW sX` -/

private theorem elem_read_128_32_ok (w : BitVec 128) (e : Nat) (he : e < 4) (s : State) :
    ∃ v, Elem_read w e 32 s = .ok v s := by
  have h1 : (((e : Int) ≥b 0) && (((e : Int) + 1) * (32 : Nat) ≤b (Sail.BitVec.length w : Int))) =
    true := by
    simp only [Sail.BitVec.length, Bool.and_eq_true, decide_eq_true_eq]; omega
  unfold Elem_read ArmFull.assert
  simp only [PreSail.assert, h1, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure]
  exact ⟨_, rfl⟩

private theorem rol_256_32_ok (v : BitVec (128 + 128)) (s : State) :
    ∃ res, ROL v 32 s = .ok res s := by
  have h1 : (((32 : Int) ≥b 0) && ((32 : Int) ≤b (Sail.BitVec.length v : Int))) = true := by
    simp only [Sail.BitVec.length, Bool.and_eq_true, decide_eq_true_eq]; omega
  unfold ROL ArmFull.assert
  simp only [PreSail.assert, h1, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure]
  exact ⟨_, rfl⟩

private theorem intRange_0_3_ok {β : Type} (f : Int → β → SailM (ForInStep β))
    (hf : ∀ (e : Int), 0 ≤ e → e ≤ 3 → ∀ b u, ∃ b', f e b u = .ok (.yield b') u)
    (init : β) (u : State) :
    ∃ res, (forIn (m := SailM)
      ({ start := (0 : Int), stop := (3 : Int), step := 1, step_pos := by omega } : IntRange)
      init f) u = .ok res u := by
  let r : IntRange := { start := (0 : Int), stop := (3 : Int), step := 1, step_pos := by omega }
  have hm0 : (0 : Int) ∈ r := by simp [r, Membership.mem]
  have hm1 : (1 : Int) ∈ r := by simp [r, Membership.mem]
  have hm2 : (2 : Int) ∈ r := by simp [r, Membership.mem]
  have hm3 : (3 : Int) ∈ r := by simp [r, Membership.mem]
  have hm4 : ¬ ((4 : Int) ∈ r) := by simp [r, Membership.mem]
  change ∃ res, IntRange.forIn'.loop r (fun a _ b => f a b) init 0 (by simp [r]) u = .ok res u
  rw [IntRange.forIn'.loop]; simp only [hm0, ↓reduceDIte]
  obtain ⟨b0, h0⟩ := hf 0 (by omega) (by omega) init u
  simp only [bind, EStateM.bind, pure, EStateM.pure, h0]
  have hs1 : (0 : Int) + r.step = 1 := rfl
  have hs2 : (1 : Int) + r.step = 2 := rfl
  have hs3 : (2 : Int) + r.step = 3 := rfl
  have hs4 : (3 : Int) + r.step = 4 := rfl
  rw [IntRange.forIn'.loop]; simp only [hs1, hm1, ↓reduceDIte]
  obtain ⟨b1, h1⟩ := hf 1 (by omega) (by omega) b0 u
  simp only [bind, EStateM.bind, pure, EStateM.pure, h1]
  rw [IntRange.forIn'.loop]; simp only [hs2, hm2, ↓reduceDIte]
  obtain ⟨b2, h2⟩ := hf 2 (by omega) (by omega) b1 u
  simp only [bind, EStateM.bind, pure, EStateM.pure, h2]
  rw [IntRange.forIn'.loop]; simp only [hs3, hm3, ↓reduceDIte]
  obtain ⟨b3, h3⟩ := hf 3 (by omega) (by omega) b2 u
  simp only [bind, EStateM.bind, pure, EStateM.pure, h3]
  rw [IntRange.forIn'.loop]; simp only [hs4, hm4, ↓reduceDIte]
  exact ⟨b3, rfl⟩

private theorem sha256hash_ok (x y w : BitVec 128) (part1 : Bool) (s : State) :
    ∃ res t, SHA256hash x y w part1 s = .ok res t ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags := by
  unfold SHA256hash
  simp only [bind, EStateM.bind, pure, EStateM.pure, occLabel, PreSail.occLabel,
    undefined_bitvector_at, PreSail.undefined_bitvector_at, PreSail.chooseAt,
    get, getThe, MonadState.get, MonadStateOf.get, EStateM.get,
    modify, modifyThe, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
  obtain ⟨st', hst'⟩ := intRange_0_3_ok
    (fun e (__s : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 128 × BitVec 128) =>
      EStateM.bind (Elem_read w e 32) fun w__0 =>
        EStateM.bind (ROL
          (BitVec.updateSubrange __s.2.2.2.snd 127 96
              (BitVec.castWidth (BitVec.castWidth (BitVec.castWidth (Sail.BitVec.extractLsb
                __s.2.2.2.snd 127 96) +
                SHAhashSIGMA1 (Sail.BitVec.extractLsb __s.2.2.2.snd 31 0)) +
                SHAchoose (Sail.BitVec.extractLsb __s.2.2.2.snd 31 0)
                  (Sail.BitVec.extractLsb __s.2.2.2.snd 63 32) (Sail.BitVec.extractLsb __s.2.2.2.snd
                    95 64)) + w__0 +
                SHAhashSIGMA0 (Sail.BitVec.extractLsb (BitVec.updateSubrange __s.2.2.2.fst 127 96
                  (BitVec.castWidth (BitVec.castWidth (BitVec.castWidth (Sail.BitVec.extractLsb
                    __s.2.2.2.snd 127 96) +
                    SHAhashSIGMA1 (Sail.BitVec.extractLsb __s.2.2.2.snd 31 0)) +
                    SHAchoose (Sail.BitVec.extractLsb __s.2.2.2.snd 31 0)
                      (Sail.BitVec.extractLsb __s.2.2.2.snd 63 32) (Sail.BitVec.extractLsb
                    __s.2.2.2.snd 95 64)) + w__0 +
                    BitVec.castWidth (Sail.BitVec.extractLsb __s.2.2.2.fst 127 96))) 31 0) +
                SHAmajority (Sail.BitVec.extractLsb __s.2.2.2.fst 31 0)
                  (Sail.BitVec.extractLsb __s.2.2.2.fst 63 32) (Sail.BitVec.extractLsb __s.2.2.2.fst
                    95 64)) +++
            BitVec.updateSubrange __s.2.2.2.fst 127 96
              (BitVec.castWidth (BitVec.castWidth (BitVec.castWidth (Sail.BitVec.extractLsb
                __s.2.2.2.snd 127 96) +
                SHAhashSIGMA1 (Sail.BitVec.extractLsb __s.2.2.2.snd 31 0)) +
                SHAchoose (Sail.BitVec.extractLsb __s.2.2.2.snd 31 0)
                  (Sail.BitVec.extractLsb __s.2.2.2.snd 63 32) (Sail.BitVec.extractLsb __s.2.2.2.snd
                    95 64)) + w__0 +
                BitVec.castWidth (Sail.BitVec.extractLsb __s.2.2.2.fst 127 96))) 32)
          fun split_vec => EStateM.pure (ForInStep.yield
            (SHAchoose (Sail.BitVec.extractLsb __s.2.2.2.snd 31 0)
                (Sail.BitVec.extractLsb __s.2.2.2.snd 63 32) (Sail.BitVec.extractLsb __s.2.2.2.snd
                  95 64),
              SHAmajority (Sail.BitVec.extractLsb __s.2.2.2.fst 31 0)
                (Sail.BitVec.extractLsb __s.2.2.2.fst 63 32) (Sail.BitVec.extractLsb __s.2.2.2.fst
                  95 64),
              BitVec.castWidth (BitVec.castWidth (BitVec.castWidth (Sail.BitVec.extractLsb
                __s.2.2.2.snd 127 96) +
                SHAhashSIGMA1 (Sail.BitVec.extractLsb __s.2.2.2.snd 31 0)) +
                SHAchoose (Sail.BitVec.extractLsb __s.2.2.2.snd 31 0)
                  (Sail.BitVec.extractLsb __s.2.2.2.snd 63 32) (Sail.BitVec.extractLsb __s.2.2.2.snd
                    95 64)) + w__0,
              Sail.BitVec.extractLsb split_vec 127 0,
              Sail.BitVec.extractLsb split_vec 255 128)))
    (fun e he0 he3 st u => by
      have h1 : ((e ≥b 0) && (((e + 1) * (32 : Nat)) ≤b (Sail.BitVec.length w : Int))) = true := by
        simp only [Sail.BitVec.length, Bool.and_eq_true, decide_eq_true_eq]; omega
      have hElem : ∃ w0, Elem_read w e 32 u = .ok w0 u := by
        unfold Elem_read ArmFull.assert
        simp only [PreSail.assert, h1, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure]
        exact ⟨_, rfl⟩
      obtain ⟨w0, hw0⟩ := hElem
      simp only [EStateM.bind, hw0]
      unfold ROL ArmFull.assert
      simp only [PreSail.assert, Sail.BitVec.length,
        show (((32 : Int) ≥b 0) && ((32 : Int) ≤b ((128 + 128 : Nat) : Int))) = true by decide,
        ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure]
      exact ⟨_, rfl⟩)
    _ _
  erw [hst']
  exact ⟨_, _, rfl, rfl, rfl, trivial⟩

/-- `genRandomNum` followed by `X_set t 64` preserves `ExecW sX`. -/
private theorem ewME_genRandomNum_xSet {sX : State} (t : Int) (ht : 0 ≤ t ∧ t ≤ 31)
    (isRNDRRS : Bool) :
    EwME sX (do
      let w__140 ← (liftM (genRandomNum isRNDRRS) : SailME Unit (BitVec 64))
      liftM (X_set t 64 w__140)) := by
  intro s hW
  have h1 : ∃ v u, genRandomNum isRNDRRS s = .ok v u ∧ ExecW sX u := by
    unfold genRandomNum
    simp only [bind, EStateM.bind, pure, EStateM.pure, readReg, PreSail.readReg,
      writeReg, PreSail.writeReg, get, getThe, MonadState.get, MonadStateOf.get, EStateM.get,
      modify, modifyThe, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, Register.PSTATE]
    let s1 : State := { s with regs := { s.regs with PSTATE :=
      { s.regs.PSTATE with
        N := Sail.BitVec.extractLsb 0#4 3 3,
        Z := Sail.BitVec.extractLsb 0#4 2 2,
        C := Sail.BitVec.extractLsb 0#4 1 1,
        V := Sail.BitVec.extractLsb 0#4 0 0 } } }
    have hWs1 : ExecW sX s1 := by
      have hI : ExecInvW [] s s := by
        refine ⟨⟨⟨hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, fun _ => rfl,
          ⟨rfl, fun _ h => absurd rfl h,
           fun _ _ _ _ _ _ => ⟨fun _ _ _ => rfl, id, fun _ => rfl, Or.inr rfl⟩,
           fun _ h => h⟩⟩,
          fun l _ => UserView.LocAlg.copy_self l s.regs⟩, rfl⟩
      have hd : S3SysRegW.W03RegDelta s.regs s1.regs :=
        S3SysRegW.W03RegDelta.nzcv _ _ _ _ _
      have hW1 := execW_of_w03RegDelta (W := []) (sX := s) hI hd rfl rfl
      exact ⟨hW1.1, hW1.2.1, hW1.2.2.1, hW1.2.2.2.1,
        fun va => (hW1.2.2.2.2.1 va).trans (hW.2.2.2.2.1 va), hW.2.2.2.2.2⟩
    obtain ⟨res, u, hsha, hr, hm, ht'⟩ := sha256hash_ok _ _ _ true s1
    erw [hsha]
    exact ⟨_, u, rfl, execW_same hr hm ht' hWs1⟩
  obtain ⟨v, u, hgen, hWu⟩ := h1
  obtain ⟨u2, hxset, hWu2⟩ := ewME_xSet64 t ht v u hWu
  refine ⟨u2, ?_, hWu2⟩
  simp only [bind, ExceptT.bind, ExceptT.bindCont, liftM, monadLift, MonadLiftT.monadLift,
    MonadLift.monadLift, ExceptT.lift, ExceptT.run, ExceptT.mk, Functor.map, EStateM.map,
    EStateM.bind, hgen]
  exact hxset

/-! ## Pre-phase linear `PsOrGTME` lemmas for `AArch64_SysRegRead` -/

private theorem psOrGTME_read_pre_crn14 {W : Footprint} {sX : State} {E : State → Prop}
    (ctx : SysRegCtx W sX E) (crm op2 : Int) :
    PsOrGTME W sX E
      (do
        let w__17 ← (( do
          if ((← do
               let w__2 ← (( do (GetNumEventCounters ()) ) : SailME Unit Int )
               (pure ((((BitVec.toNat ((integer_subrange crm 1 0) +++ (integer_subrange op2 2 0)))
                 >b (w__2 -i 1)) : Bool)))) : Bool)
          then (pure true)
          else
            (do
              if ((← do
                   if ((← do
                        (EL2Enabled ())) : Bool)
                   then
                     (do
                       if ((← do
                            let w__4 ← (( do readReg Register.PSTATE ) : SailME Unit ProcState )
                            (pure (((w__4.EL == EL1) : Bool)))) : Bool)
                       then (pure true)
                       else
                         (do
                           if ((← do
                                let w__5 ← (( do readReg Register.PSTATE ) : SailME Unit ProcState )
                                (pure (((w__5.EL == EL0) : Bool)))) : Bool)
                           then
                             (do
                               if ((← do
                                    if ((((Sail.BitVec.castWidth (m := 2) (integer_subrange crm 3
                    2)) == 0b10#2) : Bool) : Bool)
                                    then
                                      (do
                                        let w__6 ← (( do readReg Register.PMUSERENR_EL0 ) : SailME
                    Unit (BitVec 64) )
                                        let w__7 ← (( do readReg Register.PMUSERENR_EL0 ) : SailME
                    Unit (BitVec 64) )
                                        (pure (((((_get_PMUSERENR_EL0_Type_ER w__6) +++
                    (_get_PMUSERENR_EL0_Type_EN w__7)) != 0b00#2) : Bool))))
                                    else (pure false)) : Bool)
                               then (pure true)
                               else
                                 (do
                                   if ((((Sail.BitVec.castWidth (m := 2) (integer_subrange crm 3 2))
                    == 0b11#2) : Bool) : Bool)
                                   then
                                     (do
                                       let w__9 ← (( do readReg Register.PMUSERENR_EL0 ) : SailME
                    Unit (BitVec 64) )
                                       (pure ((((_get_PMUSERENR_EL0_Type_EN w__9) == 1#1) : Bool))))
                                   else (pure false)))
                           else (pure false)))
                   else (pure false)) : Bool)
              then
                (do
                  let w__15 ← (( do (AArch64_GetNumEventCountersAccessible ()) ) : SailME Unit Int )
                  (pure ((((BitVec.toNat ((integer_subrange crm 1 0) +++ (integer_subrange op2 2
                    0))) >b (w__15 -i 1)) : Bool))))
              else (pure false)) ) : SailME Unit Bool )
        if (w__17 : Bool)
        then
          (do
            let w__18 ← (( do (GetNumEventCounters ()) ) : SailME Unit Int )
            if (((BitVec.toNat ((integer_subrange crm 1 0) +++ (integer_subrange op2 2 0))) >b
              (w__18 -i 1)) : Bool)
            then sailThrow ((exception.Error_Undefined ()))
            else
              (do
                (AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x18#8))))
        else (pure (()))) := by
  intro s hs
  have hel : s.regs.PSTATE.EL = EL0 := hs.1.1.1.1.user.el0
  have ⟨hen, her, _, _⟩ := ctx.perfOff s hs
  have hnum : GetNumEventCounters () s = .ok (Register.NUM_PMU_COUNTERS.get s.regs) s := by
    unfold GetNumEventCounters __IMPDEF_integer ImpDefInt; rfl
  have hrun_el2 := IsaWitness.Std.Mem.el2_run s.regs hs.1.1.1.1.user.noAArch32Above
    hs.1.1.1.1.user.aa64el0 s rfl
  have hmte : (skipState (el2Sites s.regs) s).mem = s.mem ∧
      (skipState (el2Sites s.regs) s).tags = s.tags := by
    unfold skipState; exact bumpsState_mt_r (el2Sites s.regs) s
  have hsr := skipState_regs (el2Sites s.regs) s
  cases hgt : (((BitVec.toNat ((integer_subrange crm 1 0) +++ (integer_subrange op2 2 0)) : Int) >b
      (Register.NUM_PMU_COUNTERS.get s.regs -i 1)) : Bool)
  · -- >b is false: inner EL2/PMUSERENR check is also false -> returns pure ()!
    left
    by_cases he2 : SimdAccess.el2At s.regs = true
    · refine ⟨skipState (el2Sites s.regs) s, ?_, hsr, hmte.1, hmte.2⟩
      simp only [bind, ExceptT.bind, ExceptT.bindCont, liftM, monadLift, MonadLiftT.monadLift,
        MonadLift.monadLift, ExceptT.lift, ExceptT.run, ExceptT.mk, Functor.map, EStateM.map,
        EStateM.bind, pure, ExceptT.pure, EStateM.pure, readReg, PreSail.readReg, get, getThe,
        MonadState.get, MonadStateOf.get, EStateM.get, Register.PSTATE, Register.PMUSERENR_EL0,
        hnum, hgt, hrun_el2, he2, hsr, hel, hen, her,
        show (EL0 == EL1) = false by decide, show (EL0 == EL0) = true by decide,
        show (0#1 +++ 0#1 != 0b00#2) = false by decide, show (0#1 == 1#1) = false by decide,
        Bool.false_eq_true, ↓reduceIte]
      cases ((Sail.BitVec.castWidth (m := 2) (integer_subrange crm 3 2)) == 0b10#2) <;>
        cases ((Sail.BitVec.castWidth (m := 2) (integer_subrange crm 3 2)) == 0b11#2) <;>
        simp only [Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure,
          ExceptT.bindCont, ExceptT.pure, EStateM.map, Except.ok, readReg, PreSail.readReg, get,
          getThe, MonadState.get, MonadStateOf.get, EStateM.get, Register.PMUSERENR_EL0, hsr, hen,
          her, show (0#1 +++ 0#1 != 0b00#2) = false by decide, show (0#1 == 1#1) = false by decide]
    · have he2f : SimdAccess.el2At s.regs = false := Bool.eq_false_iff.mpr he2
      refine ⟨skipState (el2Sites s.regs) s, ?_, hsr, hmte.1, hmte.2⟩
      simp only [bind, ExceptT.bind, ExceptT.bindCont, liftM, monadLift, MonadLiftT.monadLift,
        MonadLift.monadLift, ExceptT.lift, ExceptT.run, ExceptT.mk, Functor.map, EStateM.map,
        EStateM.bind, pure, ExceptT.pure, EStateM.pure, hnum, hgt, hrun_el2, he2f,
        Bool.false_eq_true, ↓reduceIte]
  · -- >b is true: immediately throws Error_Undefined!
    right
    refine ⟨exception.Error_Undefined (), s, ?_, by decide,
      by simp only [IsExceptionTaken]; exact weakOfInv hs⟩
    simp only [bind, ExceptT.bind, ExceptT.bindCont, liftM, monadLift, MonadLiftT.monadLift,
      MonadLift.monadLift, ExceptT.lift, ExceptT.run, ExceptT.mk, Functor.map, EStateM.map,
      EStateM.bind, pure, ExceptT.pure, EStateM.pure, hnum, hgt, ↓reduceIte]
    rfl

private theorem psOrGTME_read_pre_crn9 {W : Footprint} {sX : State} {E : State → Prop}
    (ctx : SysRegCtx W sX E) (op2 : Int) :
    PsOrGTME W sX E
      (do
        let w__38 ← (( do
          if ((← do
               let w__21 ← (( do readReg Register.PMSELR_EL0 ) : SailME Unit (BitVec 64) )
               let w__22 ← (( do (GetNumEventCounters ()) ) : SailME Unit Int )
               (pure ((((BitVec.toNat (_get_PMSELR_EL0_Type_SEL w__21)) >b (w__22 -i 1)) : Bool))))
                 : Bool)
          then (pure true)
          else
            (do
              if ((← do
                   if ((← do
                        (EL2Enabled ())) : Bool)
                   then
                     (do
                       if ((← do
                            let w__24 ← (( do readReg Register.PSTATE ) : SailME Unit ProcState )
                            (pure (((w__24.EL == EL1) : Bool)))) : Bool)
                       then (pure true)
                       else
                         (do
                           if ((← do
                                let w__25 ← (( do readReg Register.PSTATE ) : SailME Unit ProcState
                    )
                                (pure (((w__25.EL == EL0) : Bool)))) : Bool)
                           then
                             (do
                               if ((← do
                                    if (((op2 == 2) : Bool) : Bool)
                                    then
                                      (do
                                        let w__26 ← (( do readReg Register.PMUSERENR_EL0 ) : SailME
                    Unit (BitVec 64) )
                                        let w__27 ← (( do readReg Register.PMUSERENR_EL0 ) : SailME
                    Unit (BitVec 64) )
                                        (pure (((((_get_PMUSERENR_EL0_Type_ER w__26) +++
                    (_get_PMUSERENR_EL0_Type_EN w__27)) != 0b00#2) : Bool))))
                                    else (pure false)) : Bool)
                               then (pure true)
                               else
                                 (do
                                   if (((op2 == 1) : Bool) : Bool)
                                   then
                                     (do
                                       let w__29 ← (( do readReg Register.PMUSERENR_EL0 ) : SailME
                    Unit (BitVec 64) )
                                       (pure ((((_get_PMUSERENR_EL0_Type_EN w__29) == 1#1) :
                    Bool))))
                                   else (pure false)))
                           else (pure false)))
                   else (pure false)) : Bool)
              then
                (do
                  let w__35 ← (( do readReg Register.PMSELR_EL0 ) : SailME Unit (BitVec 64) )
                  let w__36 ← (( do (AArch64_GetNumEventCountersAccessible ()) ) : SailME Unit Int )
                  (pure ((((BitVec.toNat (_get_PMSELR_EL0_Type_SEL w__35)) >b (w__36 -i 1)) :
                    Bool))))
              else (pure false)) ) : SailME Unit Bool )
        if (w__38 : Bool)
        then
          (do
            let w__39 ← (( do readReg Register.PMSELR_EL0 ) : SailME Unit (BitVec 64) )
            let w__40 ← (( do (GetNumEventCounters ()) ) : SailME Unit Int )
            if (((BitVec.toNat (_get_PMSELR_EL0_Type_SEL w__39)) >b (w__40 -i 1)) : Bool)
            then sailThrow ((exception.Error_Undefined ()))
            else
              (do
                (AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x18#8))))
        else (pure (()))) := by
  intro s hs
  have hel : s.regs.PSTATE.EL = EL0 := hs.1.1.1.1.user.el0
  have ⟨hen, her, _, _⟩ := ctx.perfOff s hs
  have hnum : GetNumEventCounters () s = .ok (Register.NUM_PMU_COUNTERS.get s.regs) s := by
    unfold GetNumEventCounters __IMPDEF_integer ImpDefInt; rfl
  have hrun_el2 := IsaWitness.Std.Mem.el2_run s.regs hs.1.1.1.1.user.noAArch32Above
    hs.1.1.1.1.user.aa64el0 s rfl
  have hmte : (skipState (el2Sites s.regs) s).mem = s.mem ∧
      (skipState (el2Sites s.regs) s).tags = s.tags := by
    unfold skipState; exact bumpsState_mt_r (el2Sites s.regs) s
  have hsr := skipState_regs (el2Sites s.regs) s
  cases hgt : (((BitVec.toNat (_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get s.regs)) : Int) >b
      (Register.NUM_PMU_COUNTERS.get s.regs -i 1)) : Bool)
  · left
    by_cases he2 : SimdAccess.el2At s.regs = true
    · refine ⟨skipState (el2Sites s.regs) s, ?_, hsr, hmte.1, hmte.2⟩
      simp only [bind, ExceptT.bind, ExceptT.bindCont, liftM, monadLift, MonadLiftT.monadLift,
        MonadLift.monadLift, ExceptT.lift, ExceptT.run, ExceptT.mk, Functor.map, EStateM.map,
        EStateM.bind, pure, ExceptT.pure, EStateM.pure, readReg, PreSail.readReg, get, getThe,
        MonadState.get, MonadStateOf.get, EStateM.get, Register.PSTATE, Register.PMUSERENR_EL0,
        Register.PMSELR_EL0, hnum, hgt, hrun_el2, he2, hsr, hel, hen, her,
        show (EL0 == EL1) = false by decide, show (EL0 == EL0) = true by decide,
        show (0#1 +++ 0#1 != 0b00#2) = false by decide, show (0#1 == 1#1) = false by decide,
        Bool.false_eq_true, ↓reduceIte]
      cases (op2 == 2) <;> cases (op2 == 1) <;>
        simp only [Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure,
          ExceptT.bindCont, ExceptT.pure, EStateM.map, Except.ok, readReg, PreSail.readReg, get,
          getThe, MonadState.get, MonadStateOf.get, EStateM.get, Register.PMUSERENR_EL0, hsr, hen,
          her, show (0#1 +++ 0#1 != 0b00#2) = false by decide, show (0#1 == 1#1) = false by decide]
    · have he2f : SimdAccess.el2At s.regs = false := Bool.eq_false_iff.mpr he2
      refine ⟨skipState (el2Sites s.regs) s, ?_, hsr, hmte.1, hmte.2⟩
      simp only [bind, ExceptT.bind, ExceptT.bindCont, liftM, monadLift, MonadLiftT.monadLift,
        MonadLift.monadLift, ExceptT.lift, ExceptT.run, ExceptT.mk, Functor.map, EStateM.map,
        EStateM.bind, pure, ExceptT.pure, EStateM.pure, readReg, PreSail.readReg, get, getThe,
        MonadState.get, MonadStateOf.get, EStateM.get, Register.PMSELR_EL0, hnum, hgt, hrun_el2,
        he2f, Bool.false_eq_true, ↓reduceIte]
  · right
    refine ⟨exception.Error_Undefined (), s, ?_, by decide,
      by simp only [IsExceptionTaken]; exact weakOfInv hs⟩
    simp only [bind, ExceptT.bind, ExceptT.bindCont, liftM, monadLift, MonadLiftT.monadLift,
      MonadLift.monadLift, ExceptT.lift, ExceptT.run, ExceptT.mk, Functor.map, EStateM.map,
      EStateM.bind, pure, ExceptT.pure, EStateM.pure, readReg, PreSail.readReg, get, getThe,
      MonadState.get, MonadStateOf.get, EStateM.get, Register.PMSELR_EL0, hnum, hgt, ↓reduceIte]
    rfl

/-! ## Main theorem: `AArch64_SysRegRead` at EL0 -/

private theorem gtmeAt_have_ite_seq {W : Footprint} {sX : State} {E : State → Prop} {r0 : Regs}
    {c : Bool} {a b : SailME Unit Unit}
    (ha : PsOrGTME W sX E a) (hb : GTMEAt W sX E r0 b) :
    GTMEAt W sX E r0 (have __do_jp : Unit → SailME Unit Unit := fun _ => b;
      if c = true then a >>= fun r => __do_jp r else __do_jp ()) :=
  gtmeAt_ite_bind_same ha hb

private theorem ewME_ite_seq {sX : State} {c : Bool} {a b : SailME Unit Unit}
    (ha : c = true → EwME sX a) (hb : EwME sX b) :
    EwME sX (if c = true then a >>= fun _ => b else b) := by
  cases hc : c with
  | true => simp only [↓reduceIte]; exact ewME_seq (ha hc) hb
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hb

private theorem ewME_have_ite_seq {sX : State} {c : Bool} {a b : SailME Unit Unit}
    (ha : c = true → EwME sX a) (hb : EwME sX b) :
    EwME sX (have __do_jp : Unit → SailME Unit Unit := fun _ => b;
      if c = true then a >>= fun r => __do_jp r else __do_jp ()) := by
  dsimp only
  cases hc : c with
  | true => simp only [↓reduceIte]; exact ewME_seq (ha hc) hb
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hb

theorem sysRegRead_gt {W : Footprint} {sX : State} {E : State → Prop}
    (ctx : SysRegCtx W sX E) (hTrap : SysTrapExc W sX E) (ex : SysRegWriteExtra W sX)
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (hPmuMaskW : PwW sX (PMUCounterMask ()))
    (hPmuAccW : PwW sX (AArch64_GetNumEventCountersAccessible ()))
    (op0 op1 crn crm op2 t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31)
    (hRange : (0 ≤ op0 ∧ op0 ≤ 3) ∧ (0 ≤ op1 ∧ op1 ≤ 7) ∧
              (0 ≤ crn ∧ crn ≤ 15) ∧ (0 ≤ crm ∧ crm ≤ 15) ∧ (0 ≤ op2 ∧ op2 ≤ 7))
    (hNotImp : ¬ ((op0 = 1 ∨ op0 = 3) ∧ (crn = 11 ∨ crn = 15)))
    (hNotPmxev : ¬ (op0 = 3 ∧ op1 = 3 ∧ crn = 9 ∧ crm = 13 ∧ op2 = 2)) :
    GT W sX E (AArch64_SysRegRead op0 op1 crn crm op2 t) := by
  unfold AArch64_SysRegRead
  have hNotImpBV := notImpDef_bv op0 crn hRange.1 hRange.2.2.1 hNotImp
  intro s hs
  obtain ⟨vx, _, hvx_all⟩ := xRead64_det t ht s
  refine (?_ : GTMEAt W sX E s.regs _) s hs rfl
  repeat (first
    | (with_reducible apply gtmeAt_bind_assoc)
    | (with_reducible apply gtmeAt_bind_pure)
    | (with_reducible refine gtmeAt_bind_ps (ps_occLabel _) fun _ => ?_)
    | (with_reducible refine gtmeAt_bind_ps (ps_undef_int _) fun _ => ?_)
    | (with_reducible refine gtmeAt_bind_ps (ps_readReg _) fun _ => ?_)
    | (proj_guard_head_have;
        with_reducible refine gtmeAt_have_ite_seq (psOrGTME_amcgcr_then crm op2) ?_)
    | (proj_guard_head_have;
        with_reducible refine gtmeAt_have_ite_seq (psOrGTME_read_pre_crn14 ctx crm op2) ?_)
    | (proj_guard_head_have; refine gtmeAt_have_ite_seq (psOrGTME_read_pre_crn9 ctx op2) ?_)
    | (with_reducible refine gtmeAt_ite_bind_same (psOrGTME_amcgcr_then crm op2) ?_)
    | (with_reducible refine gtmeAt_ite_bind_same (psOrGTME_read_pre_crn14 ctx crm op2) ?_)
    | (proj_guard_head_have; refine gtmeAt_have_ite_seq (psOrGTME_read_pre_crn9 ctx op2) ?_)
        | (with_reducible refine gtmeAt_ite_bind_same (psOrGTME_read_pre_crn9 ctx op2) ?_)
    | (with_reducible apply gtmeAt_bind_xRead64 hvx_all)
    | ((with_reducible apply gtmeAt_bind_readPSTATE); intro _ hEL; try simp only [hEL]))
  -- Handle `w__20` cleanly by cases on `(op0==3 && op1==3 && crn==9 && crm==13 && (op2==1 ||
  -- op2==2))`
  dsimp only
  by_cases hw20c : (((((op0 == 3) && (op1 == 3)) && (crn == 9)) && (crm == 13)) && ((op2 == 1) ||
    (op2 == 2))) = true
  · have hpmu : ReadPmuNoOk op0 op1 crn crm op2 := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hw20c
      rcases hw20c.2 with ho1 | ho2
      · exact Or.inr ⟨hw20c.1.1.1.1, hw20c.1.1.1.2, hw20c.1.1.2, hw20c.1.2, ho1⟩
      · exact False.elim (hNotPmxev ⟨hw20c.1.1.1.1, hw20c.1.1.1.2, hw20c.1.1.2, hw20c.1.2, ho2⟩)
    simp only [hw20c, ↓reduceIte]
    repeat (first
      | (with_reducible apply gtmeAt_bind_assoc)
      | (with_reducible refine gtmeAt_bind_ps (ps_readReg _) fun _ => ?_)
      | (with_reducible apply gtmeAt_bind_pure)
      | (refine gtmeAt_ite_bind_same (psOrGTME_read_pre_crn9 ctx op2) ?_)
      | (with_reducible apply gtmeAt_bind_xRead64 hvx_all)
      | ((with_reducible apply gtmeAt_bind_readPSTATE); intro _ hEL; try simp only [hEL]))
    exact gtmeAt_bind_autoGenRead_noOk (autoGenRead_noOk_of_pmu ctx hTrap op0 op1 crn crm op2 t
      hpmu) _
  · have hw20f := Bool.eq_false_iff.mpr hw20c
    simp only [hw20f, Bool.false_eq_true, ↓reduceIte]
    repeat (first
      | (with_reducible apply gtmeAt_bind_assoc)
      | (with_reducible apply gtmeAt_bind_pure)
      | (with_reducible apply gtmeAt_ite_false)
      | (with_reducible apply gtmeAt_bind_xRead64 hvx_all)
      | ((with_reducible apply gtmeAt_bind_readPSTATE); intro _ hEL; try simp only [hEL]))
    by_cases h1 : ReadPostNoOk op0 op1 crn crm op2
    · exact gtmeAt_bind_autoGenRead_noOk (autoGenRead_noOk_of_postEnc hTrap ex op0 op1 crn crm op2 t
      h1) _
    · by_cases h2 : ReadPmuNoOk op0 op1 crn crm op2
      · exact gtmeAt_bind_autoGenRead_noOk (autoGenRead_noOk_of_pmu ctx hTrap op0 op1 crn crm op2 t
        h2) _
      · by_cases h3 : ReadBrbNoOk op0 op1 crn crm op2
        · exact gtmeAt_bind_autoGenRead_noOk (autoGenRead_noOk_of_brb op0 op1 crn crm op2 t h3) _
        · refine gtmeAt_bind_autoGenRead_gw
            (AutoGenRead.autoGen_sysRegRead_gt ctx hd EL0 _ _ _ _ _ t ht
              (unalloc_sysReg_gt hTrap _ _ _ _ _ true t hNotImpBV)) ?_
          -- Kill all ReadPostNoOk / ReadPmuNoOk / ReadBrbNoOk conditions in the post-phase!
          have hr1 : (((((op0 == 3) && (crn == 10)) && (crm == 5)) && (op2 == 0)) && ((op1 == 0) ||
            (op1 == 5))) = false :=
            Bool.eq_false_iff.mpr fun h => by
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
              exact h1 (Or.inl ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2.elim Or.inl (fun h5 =>
                Or.inr (Or.inr h5))⟩)
          have hr2 : (((((op0 == 3) && (crn == 10)) && (crm == 5)) && (op2 == 0)) && (op1 == 4)) =
            false :=
            Bool.eq_false_iff.mpr fun h => by
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              exact h1 (Or.inl ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, Or.inr (Or.inl h.2)⟩)
          have hr3 : (((((op0 == 3) && (crn == 9)) && (op1 == 0)) && (op2 == 7)) && (crm == 10)) =
            false :=
            Bool.eq_false_iff.mpr fun h => by
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              exact h1 (Or.inr (Or.inl ⟨h.1.1.1.1, h.1.1.2, h.1.1.1.2, h.2, h.1.2⟩))
          have hr4 : (((((op0 == 3) && (op1 == 3)) && (crn == 9)) && (crm == 13)) && ((op2 == 1) ||
            (op2 == 2))) = false :=
            Bool.eq_false_iff.mpr fun h => by
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
              rcases h.2 with ho1 | ho2
              · exact h2 (Or.inr ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, ho1⟩)
              · exact hNotPmxev ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, ho2⟩
          have hr5 : ((((op0 == 3) && (crn == 14)) && (op1 == 3)) &&
              ((Sail.BitVec.castWidth (m := 2) (integer_subrange crm 3 2) == 0b10#2) ||
               (Sail.BitVec.castWidth (m := 2) (integer_subrange crm 3 2) == 0b11#2))) = false :=
            Bool.eq_false_iff.mpr fun h => by
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
              have hcrm : 8 ≤ crm ∧ crm ≤ 15 := by
                have hc : crm = 0 ∨ crm = 1 ∨ crm = 2 ∨ crm = 3 ∨ crm = 4 ∨ crm = 5 ∨ crm = 6 ∨ crm
                  = 7 ∨
                    crm = 8 ∨ crm = 9 ∨ crm = 10 ∨ crm = 11 ∨ crm = 12 ∨ crm = 13 ∨ crm = 14 ∨ crm =
                    15 := by omega
                rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                all_goals first | omega | (rcases h.2 with h' | h' <;> cases h')
              exact h2 (Or.inl ⟨h.1.1.1, h.1.2, h.1.1.2, hcrm.1, hcrm.2, hRange.2.2.2.2.1,
                hRange.2.2.2.2.2⟩)
          have hr5b : ((((op0 == 3) && (crn == 14)) && (op1 == 3)) &&
              ((Sail.BitVec.castWidth (m := 2) (integer_subrange crm 3 2) == 0b10#2) ||
               ((Sail.BitVec.castWidth (m := 2) (integer_subrange crm 3 2) == 0b11#2) &&
                ((Sail.BitVec.castWidth (m := 5) ((integer_subrange crm 1 0) +++ (integer_subrange
                  op2 2 0))) != 0b11111#5)))) = false :=
            Bool.eq_false_iff.mpr fun h => by
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
              have hcrm : 8 ≤ crm ∧ crm ≤ 15 := by
                have hc : crm = 0 ∨ crm = 1 ∨ crm = 2 ∨ crm = 3 ∨ crm = 4 ∨ crm = 5 ∨ crm = 6 ∨ crm
                  = 7 ∨
                    crm = 8 ∨ crm = 9 ∨ crm = 10 ∨ crm = 11 ∨ crm = 12 ∨ crm = 13 ∨ crm = 14 ∨ crm =
                    15 := by omega
                rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                all_goals first | omega | (rcases h.2 with h' | ⟨h', _⟩ <;> cases h')
              exact h2 (Or.inl ⟨h.1.1.1, h.1.2, h.1.1.2, hcrm.1, hcrm.2, hRange.2.2.2.2.1,
                hRange.2.2.2.2.2⟩)
          have hr6 : (((((op0 == 3) && (op1 == 0)) && (crn == (BitVec.toNat 0xA#4))) && (op2 == 0))
            && (crm == 5)) = false :=
            Bool.eq_false_iff.mpr fun h => by
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              have h10 : (BitVec.toNat 0xA#4 : Int) = 10 := by decide
              exact h1 (Or.inl ⟨h.1.1.1.1, by omega, h.2, h.1.2, Or.inl h.1.1.1.2⟩)
          have hr7 : (((((op0 == 3) && (crn == (BitVec.toNat 0xC#4))) && (op1 == 0)) && (op2 == 0))
            && (crm == 1)) = false :=
            Bool.eq_false_iff.mpr fun h => by
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              have h12 : (BitVec.toNat 0xC#4 : Int) = 12 := by decide
              exact h1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1.1.1.1, h.1.1.2, by omega, h.2,
                h.1.2⟩)))))
          have hr8 : (((((op0 == 3) && (crn == 0)) && (op1 == 1)) && ((op2 == 0) || (op2 == 2))) &&
            (crm == 0)) = false :=
            Bool.eq_false_iff.mpr fun h => by
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
              exact h1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1.1.1.1, h.1.1.2,
                h.1.1.1.2, h.2, h.1.2⟩))))))
          have hr9 : ((((op0 == 2) && (op1 == 1)) && (crn == 8)) &&
              ((op2 == 0) || ((op2 == 1) || ((op2 == 2) || ((op2 == 4) || ((op2 == 5) || (op2 ==
                6))))))) = false :=
            Bool.eq_false_iff.mpr fun h => by
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
              exact h3 ⟨h.1.1.1, h.1.1.2, h.1.2, hRange.2.2.2.1.1, hRange.2.2.2.1.2, h.2⟩
          have hr10 : (((((op0 == 3) && (crn == 5)) && (op1 == 0)) && (op2 == 0)) && (crm == 4)) =
            false :=
            Bool.eq_false_iff.mpr fun h => by
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              exact h1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1.1.1.1, h.1.1.2,
                h.1.1.1.2, h.2, h.1.2⟩)))))))
          have hr11 : (((((op0 == 2) && (crn == 7)) && (op1 == 0)) && (op2 == 6)) && (crm == 14)) =
            false :=
            Bool.eq_false_iff.mpr fun h => by
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              exact h1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1.1.1.1,
                h.1.1.2, h.1.1.1.2, h.2, h.1.2⟩))))))))
          have hr12 : (((((op0 == 2) && (crn == 0)) && (op1 == 3)) && (op2 == 0)) && (crm == 5)) =
            false :=
            Bool.eq_false_iff.mpr fun h => by
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              exact h1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨h.1.1.1.1, h.1.1.2, h.1.1.1.2, Or.inr h.2, h.1.2⟩)))))))))
          have hr13 : (((((op0 == 2) && (crn == 0)) && (op1 == 3)) && (op2 == 0)) && (crm == 4)) =
            false :=
            Bool.eq_false_iff.mpr fun h => by
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              exact h1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨h.1.1.1.1, h.1.1.2, h.1.1.1.2, Or.inl h.2, h.1.2⟩)))))))))
          have hr14 : (((((op0 == 3) && (crn == 12)) && (op1 == 4)) && (op2 == 7)) && (crm == 11)) =
            false :=
            Bool.eq_false_iff.mpr fun h => by
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              exact h1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inl ⟨h.1.1.1.1, h.1.1.2, h.1.1.1.2, h.2, h.1.2⟩))))))))))
          have hr15 : (((((op0 == 3) && (crn == 4)) && (op1 == 0)) && (op2 == 0)) && (crm == 6)) =
            false :=
            Bool.eq_false_iff.mpr fun h => by
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              exact h1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inr (Or.inl ⟨h.1.1.1.1, h.1.1.2, h.1.1.1.2, h.2, h.1.2⟩)))))))))))
          have hr16 : (((((op0 == 3) && (crn == 1)) && (op1 == 4)) && (op2 == 0)) && (crm == 1)) =
            false :=
            Bool.eq_false_iff.mpr fun h => by
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              exact h1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inr (Or.inr (Or.inl ⟨h.1.1.1.1, h.1.1.2, h.1.1.1.2, h.2, h.1.2⟩))))))))))))
          have hr17 : (((((op0 == 3) && (crn == 12)) && (op1 == 6)) && (op2 == 2)) && (crm == 0)) =
            false :=
            Bool.eq_false_iff.mpr fun h => by
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              exact h1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inr (Or.inr (Or.inr ⟨h.1.1.1.1, h.1.1.2, h.1.1.1.2, h.2, h.1.2⟩))))))))))))
          have hr_dbg0 : ((((op0 == 2) && (op1 == 0)) && (crn == 7)) && (op2 == 6)) = true →
              (crm == 8) = false ∧ (crm == 9) = false := fun h => by
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            exact ⟨Bool.eq_false_iff.mpr fun hc => by
                simp only [beq_iff_eq] at hc
                exact h1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1.1.1, Or.inl h.1.1.2, h.1.2, Or.inl hc,
                  h.2⟩)))),
              Bool.eq_false_iff.mpr fun hc => by
                simp only [beq_iff_eq] at hc
                exact h1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1.1.1, Or.inl h.1.1.2, h.1.2, Or.inr hc,
                  h.2⟩))))⟩
          have hr_dbg1 : ((((op0 == 2) && (op1 == 1)) && (crn == 7)) && (op2 == 6)) = true →
              (crm == 8) = false ∧ (crm == 9) = false := fun h => by
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            exact ⟨Bool.eq_false_iff.mpr fun hc => by
                simp only [beq_iff_eq] at hc
                exact h1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1.1.1, Or.inr h.1.1.2, h.1.2, Or.inl hc,
                  h.2⟩)))),
              Bool.eq_false_iff.mpr fun hc => by
                simp only [beq_iff_eq] at hc
                exact h1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1.1.1, Or.inr h.1.1.2, h.1.2, Or.inr hc,
                  h.2⟩))))⟩
          apply gwME_of_ewME
          simp only [hr1, hr2, hr3, hr4, hr5, hr5b, hr6, hr7, hr8, hr9, hr10, hr11, hr12, hr13,
            hr14, hr15, hr16, hr17,
            Bool.false_eq_true, Bool.false_and, ↓reduceIte, bind_pure, pure_bind]
          -- Remaining post-phase is purely linear EwME!
          -- 1. PMCNTEN/PMOVS (3, 3, 9, 12|14, 1|2|3)
          apply ewME_ite_seq
          · intro _
            apply ewME_bind_pw hPmuMaskW; intro _
            apply ewME_bind_pw (pwW_xRead64 t ht); intro _
            exact ewME_xSet64 t ht _
          -- 2. PMCR_EL0 (3, 3, 9, 12, 0)
          apply ewME_ite_seq
          · intro _
            apply ewME_bind_pw (pwW_xRead64 t ht); intro _
            apply ewME_bind_pw hPmuAccW; intro _
            exact ewME_xSet64 t ht _
          -- 3. DBGCLAIMSET/CLR_EL1 (2, 0, 7, *, 6): crm ≠ 8, 9
          apply ewME_ite_seq
          · intro hc
            have ⟨hc8, hc9⟩ := hr_dbg0 hc
            simp only [hc8, hc9, Bool.false_eq_true, ↓reduceIte]
            exact ewME_pure
          -- 4. TRCCLAIMSET/CLR (2, 1, 7, *, 6): crm ≠ 8, 9
          apply ewME_ite_seq
          · intro hc
            have ⟨hc8, hc9⟩ := hr_dbg1 hc
            simp only [hc8, hc9, Bool.false_eq_true, ↓reduceIte]
            exact ewME_pure
          -- 5. DCZID_EL0 (3, 3, 0, 0, 7) vs CheckNVConds + RNDR/RNDRRS
          apply ewME_ite
          · intro _
            apply ewME_bind_pw (pwW_readReg _); intro _
            apply ewME_ite
            · intro _
              apply ewME_bind_pw pwW_isInHost; intro _
              apply ewME_ite
              · intro _
                apply ewME_bind_pw (pwW_xRead64 t ht); intro _
                apply ewME_bind_pw (pwW_readReg _); intro _
                exact ewME_xSet64 t ht _
              · intro _
                apply ewME_bind_pw (pwW_xRead64 t ht); intro _
                apply ewME_bind_assoc; apply ewME_bind_pw (pwW_readReg _); intro _
                apply ewME_bind_ite
                · intro _; apply ewME_bind_pure; exact ewME_xSet64 t ht _
                · intro _; apply ewME_bind_assoc; apply ewME_bind_pw pwW_el2Enabled; intro _
                  apply ewME_bind_ite
                  · intro _; apply ewME_bind_assoc; apply ewME_bind_pw (pwW_readReg _); intro _
                    apply ewME_bind_pure; exact ewME_xSet64 t ht _
                  · intro _; apply ewME_bind_pure; exact ewME_xSet64 t ht _
            · intro _
              apply ewME_bind_pw (pwW_readReg _); intro _
              apply ewME_ite
              · intro _
                apply ewME_bind_pw (pwW_xRead64 t ht); intro _
                apply ewME_bind_assoc; apply ewME_bind_pw pwW_el2Enabled; intro _
                apply ewME_bind_ite
                · intro _; apply ewME_bind_assoc; apply ewME_bind_pw (pwW_readReg _); intro _
                  apply ewME_bind_pure; exact ewME_xSet64 t ht _
                · intro _; apply ewME_bind_pure; exact ewME_xSet64 t ht _
              · intro _; exact ewME_pure
          · intro _
            apply ewME_bind_pw (pwW_checkNVConds _ _ _ _ _); intro _
            apply ewME_ite_seq
            · intro _
              apply ewME_bind_pw (pwW_xRead64 t ht); intro _
              exact ewME_xSet64 t ht _
            · apply ewME_ite
              · intro _
                apply ewME_seq _ ewME_pure
                apply ewME_bind_ite
                · intro _; exact ewME_genRandomNum_xSet t ht false
                · intro _; exact ewME_genRandomNum_xSet t ht true
              · intro _; exact ewME_pure

end IsaWitness.ModelIface.Step.SysReg.Projected.WrapRead
