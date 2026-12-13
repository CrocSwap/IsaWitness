/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public meta import IsaWitness.ModelIface.Core.Tools.Replay
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.A64EL0

/-! # Replay of the `KeepsA64EL0` propGen scripts

Ported with tools/modeliface_step/gen_ka_replay.py. `<family>_rec` records (porting step),
`<family>_replay` replays the script `#replay_table` loaded for the declaration. The
alternatives are `ka_step_no_unfold`'s 66, in its order, then the family's own. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Closure

namespace IsaWitness.Std.UserView.Decode
public section

open Lean Meta IsaWitness.Replay in
/-- Fast paths: `ka_bind`, `ka_pure`, `ka_read`, `ka_throwUser`, built in MetaM. -/
meta def kaFast : Array FastRule := #[
  FastRule.bind 4 false (mkConstWithFreshMVarLevels ``IsaWitness.Std.UserView.Decode.ka_bind),
  { idx := 7, isRun := false, head := ``Pure.pure,
    rule := (mkConstWithFreshMVarLevels ``IsaWitness.Std.UserView.Decode.ka_pure), goals := [] },
  { idx := 9, isRun := false, head := ``ArmFull.readReg,
    rule := (mkConstWithFreshMVarLevels ``IsaWitness.Std.UserView.Decode.ka_read), goals := [] },
  { idx := 12, isRun := false, head := ``ArmFull.sailThrow,
    rule := (mkConstWithFreshMVarLevels ``IsaWitness.Std.UserView.Decode.ka_throwUser), goals := []
        }]

meta initialize IsaWitness.Replay.registerFast `ka_el0 kaFast
meta initialize IsaWitness.Replay.registerFast `ka_el0_split kaFast

/-- `ka_rec_budget n [..]`: `rec_named` with the heartbeat limit raised to `n` (thousands) for
the record step: the record walk saves and restores the state around every alternative. -/
syntax (name := kaRecBudget)
  "ka_rec_budget " num " [" sepBy1(tacticSeq, ", ") "]" : tactic

open Lean Elab Tactic in
@[tactic kaRecBudget] meta def evalKaRecBudget : Tactic := fun stx => do
  let n := stx[1].isNatLit?.getD 0
  withTheReader Core.Context (fun c => { c with maxHeartbeats := n * 1000 }) do
    let d ← IsaWitness.Replay.currentDecl
    let (ks, gs) ← IsaWitness.Replay.record stx[3].getSepArgs .keep
    logInfo m!"replay_entry ({d}, {IsaWitness.Replay.scriptLit ks})"
    setGoals gs

macro "ka_el0_rec" : tactic =>
  `(tactic| ka_rec_budget 1600000 [
    (ev_beta),
    (ev_jp),
    (ev_hyp),
    (ev_ka_read_pstate_bind),
    ((ev_head Bind.bind; refine ka_bind ?_ (fun _ => ?_))),
    ((ev_head ite; ka_prune_ite)),
    ((ev_head dite; refine ka_dite (fun _ => ?_) (fun _ => ?_))),
    ((ev_head Pure.pure; exact ka_pure _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact ka_read _)),
    ((ev_head ArmFull.readReg; exact ka_read _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; first
      | exact ka_write _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      | (refine ka_writePState _ ?_ ?_; (first | assumption | rfl); (first | assumption | rfl)))),
    ((ev_head ArmFull.writeReg; first
      | exact ka_write _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      | (refine ka_writePState _ ?_ ?_; (first | assumption | rfl); (first | assumption | rfl)))),
    ((ev_head ArmFull.sailThrow; exact ka_throwUser _)),
    ((ev_head ArmFull.Functions.AArch64_TakeException; exact ka_takeException _ _ _ _)),
    ((ev_head ArmFull.Functions.Hint_Branch; refine ka_hint _ (by intro h; cases h))),
    ((ev_head ArmFull.occLabel; exact ka_occLabel _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.occLabel; exact ka_occLabel_pre _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.logEvent; exact ka_logEvent _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.chooseAt; exact ka_chooseAt _ _)),
    ((ev_head ArmFull.undefined_bitvector_at; exact ka_undefBV _ _)),
    ((ev_head ArmFull.undefined_bool_at; exact ka_undefBool _ _)),
    ((ev_head ArmFull.undefined_int_at; exact ka_undefInt _ _)),
    ((ev_head ArmFull.undefined_nat_at; exact ka_undefNat _ _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_bitvector_at; exact ka_undefBV_pre _
        _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_bool_at; exact ka_undefBool_pre _ _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_int_at; exact ka_undefInt_pre _ _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_nat_at; exact ka_undefNat_pre _ _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeByte; exact ka_writeByte _ _)),
    ((ev_head ArmFull.assert; exact ka_assert _ _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.assert; exact ka_assert _ _)),
    ((ev_head MonadExcept.throw; exact ka_throwNonUser _ (fun _ h => by cases h))),
    ((ev_head MonadExceptOf.throw; exact ka_throwNonUser _ (fun _ h => by cases h))),
    ((ev_head EStateM.throw; exact ka_throwNonUser _ (fun _ h => by cases h))),
    ((ev_head ArmFull.internal_pick_at; exact ka_pick _ _)),
    ((ev_head ArmFull.undefined_range_at; exact ka_range _ _ _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.internal_pick_at; exact ka_pick_pre _ _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_range_at; exact ka_range_pre _ _ _)),
    ((ev_head Functor.map; refine ka_map _ _ ?_)),
    ((ev_head Eq.ndrec_symm; refine ka_cast _ _ ?_)),
    ((ev_head List.forM; refine ka_forM _ _ (fun _ => ?_))),
    ((ev_head ForIn.forIn; first
      | (refine ka_intForIn _ _ _ (fun _ _ => ?_))
      | (refine ka_forIn _ _ _ (fun _ _ => ?_)))),
    ((ev_head ArmFull.sailWhileFuelM; refine ka_while _ _ _ _ (fun _ => ?_) (fun _ => ?_))),
    ((ev_head IntRange.forIn'.loop; refine ka_intLoop _ _ (fun _ _ _ => ?_) _ _ _)),
    ((ev_head ArmFull.SailME.run; refine ka_runSME _ ?_)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run; refine ka_runSME _ ?_)),
    ((ev_head Bind.bind; refine ka_bindME ?_ (fun _ => ?_))),
    ((ev_head ite; refine ka_iteME (fun _ => ?_) (fun _ => ?_))),
    ((ev_head dite; refine ka_diteME (fun _ => ?_) (fun _ => ?_))),
    ((ev_head Pure.pure; exact ka_pureME _)),
    ((ev_head ArmFull.SailME.throw; exact ka_throwME _)),
    ((ev_head ArmFull.sailThrow; exact ka_throwUserME _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.throw; exact ka_throwME _)),
    ((ev_head MonadLiftT.monadLift; refine ka_liftME _ ?_)),
    ((ev_head MonadLift.monadLift; refine ka_liftME _ ?_)),
    ((ev_head liftM; refine ka_liftME _ ?_)),
    ((ev_head Eq.ndrec_symm; refine ka_castME _ _ ?_)),
    ((ev_head ArmFull.sailWhileFuelM; refine ka_whileME _ _ _ _ (fun _ => ?_) (fun _ => ?_))),
    ((ev_head Functor.map; refine ka_mapME _ _ ?_)),
    ((ev_head ForIn.forIn; refine ka_intForInME _ _ _ (fun _ _ => ?_))),
    (ev_casesOn),
    (ev_cases),
    (ev_known IsaWitness.Std.UserView.Decode.KAAuto),
    ((subst_vars; dsimp -zeta only [Eq.ndrec_symm])),
    (assumption),
    (rfl),
    (decide)])

macro "ka_el0_replay" : tactic =>
  `(tactic| replay_named [
    (ev_beta),
    (ev_jp),
    (ev_hyp),
    (ev_ka_read_pstate_bind),
    ((ev_head Bind.bind; refine ka_bind ?_ (fun _ => ?_))),
    ((ev_head ite; ka_prune_ite)),
    ((ev_head dite; refine ka_dite (fun _ => ?_) (fun _ => ?_))),
    ((ev_head Pure.pure; exact ka_pure _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact ka_read _)),
    ((ev_head ArmFull.readReg; exact ka_read _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; first
      | exact ka_write _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      | (refine ka_writePState _ ?_ ?_; (first | assumption | rfl); (first | assumption | rfl)))),
    ((ev_head ArmFull.writeReg; first
      | exact ka_write _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      | (refine ka_writePState _ ?_ ?_; (first | assumption | rfl); (first | assumption | rfl)))),
    ((ev_head ArmFull.sailThrow; exact ka_throwUser _)),
    ((ev_head ArmFull.Functions.AArch64_TakeException; exact ka_takeException _ _ _ _)),
    ((ev_head ArmFull.Functions.Hint_Branch; refine ka_hint _ (by intro h; cases h))),
    ((ev_head ArmFull.occLabel; exact ka_occLabel _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.occLabel; exact ka_occLabel_pre _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.logEvent; exact ka_logEvent _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.chooseAt; exact ka_chooseAt _ _)),
    ((ev_head ArmFull.undefined_bitvector_at; exact ka_undefBV _ _)),
    ((ev_head ArmFull.undefined_bool_at; exact ka_undefBool _ _)),
    ((ev_head ArmFull.undefined_int_at; exact ka_undefInt _ _)),
    ((ev_head ArmFull.undefined_nat_at; exact ka_undefNat _ _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_bitvector_at; exact ka_undefBV_pre _
        _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_bool_at; exact ka_undefBool_pre _ _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_int_at; exact ka_undefInt_pre _ _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_nat_at; exact ka_undefNat_pre _ _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeByte; exact ka_writeByte _ _)),
    ((ev_head ArmFull.assert; exact ka_assert _ _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.assert; exact ka_assert _ _)),
    ((ev_head MonadExcept.throw; exact ka_throwNonUser _ (fun _ h => by cases h))),
    ((ev_head MonadExceptOf.throw; exact ka_throwNonUser _ (fun _ h => by cases h))),
    ((ev_head EStateM.throw; exact ka_throwNonUser _ (fun _ h => by cases h))),
    ((ev_head ArmFull.internal_pick_at; exact ka_pick _ _)),
    ((ev_head ArmFull.undefined_range_at; exact ka_range _ _ _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.internal_pick_at; exact ka_pick_pre _ _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_range_at; exact ka_range_pre _ _ _)),
    ((ev_head Functor.map; refine ka_map _ _ ?_)),
    ((ev_head Eq.ndrec_symm; refine ka_cast _ _ ?_)),
    ((ev_head List.forM; refine ka_forM _ _ (fun _ => ?_))),
    ((ev_head ForIn.forIn; first
      | (refine ka_intForIn _ _ _ (fun _ _ => ?_))
      | (refine ka_forIn _ _ _ (fun _ _ => ?_)))),
    ((ev_head ArmFull.sailWhileFuelM; refine ka_while _ _ _ _ (fun _ => ?_) (fun _ => ?_))),
    ((ev_head IntRange.forIn'.loop; refine ka_intLoop _ _ (fun _ _ _ => ?_) _ _ _)),
    ((ev_head ArmFull.SailME.run; refine ka_runSME _ ?_)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run; refine ka_runSME _ ?_)),
    ((ev_head Bind.bind; refine ka_bindME ?_ (fun _ => ?_))),
    ((ev_head ite; refine ka_iteME (fun _ => ?_) (fun _ => ?_))),
    ((ev_head dite; refine ka_diteME (fun _ => ?_) (fun _ => ?_))),
    ((ev_head Pure.pure; exact ka_pureME _)),
    ((ev_head ArmFull.SailME.throw; exact ka_throwME _)),
    ((ev_head ArmFull.sailThrow; exact ka_throwUserME _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.throw; exact ka_throwME _)),
    ((ev_head MonadLiftT.monadLift; refine ka_liftME _ ?_)),
    ((ev_head MonadLift.monadLift; refine ka_liftME _ ?_)),
    ((ev_head liftM; refine ka_liftME _ ?_)),
    ((ev_head Eq.ndrec_symm; refine ka_castME _ _ ?_)),
    ((ev_head ArmFull.sailWhileFuelM; refine ka_whileME _ _ _ _ (fun _ => ?_) (fun _ => ?_))),
    ((ev_head Functor.map; refine ka_mapME _ _ ?_)),
    ((ev_head ForIn.forIn; refine ka_intForInME _ _ _ (fun _ _ => ?_))),
    (ev_casesOn),
    (ev_cases),
    (ev_known IsaWitness.Std.UserView.Decode.KAAuto),
    ((subst_vars; dsimp -zeta only [Eq.ndrec_symm])),
    (assumption),
    (rfl),
    (decide)])

macro "ka_el0_split_rec" : tactic =>
  `(tactic| ka_rec_budget 1600000 [
    (ev_beta),
    (ev_jp),
    (ev_hyp),
    (ev_ka_read_pstate_bind),
    ((ev_head Bind.bind; refine ka_bind ?_ (fun _ => ?_))),
    ((ev_head ite; ka_prune_ite)),
    ((ev_head dite; refine ka_dite (fun _ => ?_) (fun _ => ?_))),
    ((ev_head Pure.pure; exact ka_pure _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact ka_read _)),
    ((ev_head ArmFull.readReg; exact ka_read _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; first
      | exact ka_write _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      | (refine ka_writePState _ ?_ ?_; (first | assumption | rfl); (first | assumption | rfl)))),
    ((ev_head ArmFull.writeReg; first
      | exact ka_write _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      | (refine ka_writePState _ ?_ ?_; (first | assumption | rfl); (first | assumption | rfl)))),
    ((ev_head ArmFull.sailThrow; exact ka_throwUser _)),
    ((ev_head ArmFull.Functions.AArch64_TakeException; exact ka_takeException _ _ _ _)),
    ((ev_head ArmFull.Functions.Hint_Branch; refine ka_hint _ (by intro h; cases h))),
    ((ev_head ArmFull.occLabel; exact ka_occLabel _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.occLabel; exact ka_occLabel_pre _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.logEvent; exact ka_logEvent _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.chooseAt; exact ka_chooseAt _ _)),
    ((ev_head ArmFull.undefined_bitvector_at; exact ka_undefBV _ _)),
    ((ev_head ArmFull.undefined_bool_at; exact ka_undefBool _ _)),
    ((ev_head ArmFull.undefined_int_at; exact ka_undefInt _ _)),
    ((ev_head ArmFull.undefined_nat_at; exact ka_undefNat _ _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_bitvector_at; exact ka_undefBV_pre _
        _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_bool_at; exact ka_undefBool_pre _ _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_int_at; exact ka_undefInt_pre _ _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_nat_at; exact ka_undefNat_pre _ _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeByte; exact ka_writeByte _ _)),
    ((ev_head ArmFull.assert; exact ka_assert _ _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.assert; exact ka_assert _ _)),
    ((ev_head MonadExcept.throw; exact ka_throwNonUser _ (fun _ h => by cases h))),
    ((ev_head MonadExceptOf.throw; exact ka_throwNonUser _ (fun _ h => by cases h))),
    ((ev_head EStateM.throw; exact ka_throwNonUser _ (fun _ h => by cases h))),
    ((ev_head ArmFull.internal_pick_at; exact ka_pick _ _)),
    ((ev_head ArmFull.undefined_range_at; exact ka_range _ _ _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.internal_pick_at; exact ka_pick_pre _ _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_range_at; exact ka_range_pre _ _ _)),
    ((ev_head Functor.map; refine ka_map _ _ ?_)),
    ((ev_head Eq.ndrec_symm; refine ka_cast _ _ ?_)),
    ((ev_head List.forM; refine ka_forM _ _ (fun _ => ?_))),
    ((ev_head ForIn.forIn; first
      | (refine ka_intForIn _ _ _ (fun _ _ => ?_))
      | (refine ka_forIn _ _ _ (fun _ _ => ?_)))),
    ((ev_head ArmFull.sailWhileFuelM; refine ka_while _ _ _ _ (fun _ => ?_) (fun _ => ?_))),
    ((ev_head IntRange.forIn'.loop; refine ka_intLoop _ _ (fun _ _ _ => ?_) _ _ _)),
    ((ev_head ArmFull.SailME.run; refine ka_runSME _ ?_)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run; refine ka_runSME _ ?_)),
    ((ev_head Bind.bind; refine ka_bindME ?_ (fun _ => ?_))),
    ((ev_head ite; refine ka_iteME (fun _ => ?_) (fun _ => ?_))),
    ((ev_head dite; refine ka_diteME (fun _ => ?_) (fun _ => ?_))),
    ((ev_head Pure.pure; exact ka_pureME _)),
    ((ev_head ArmFull.SailME.throw; exact ka_throwME _)),
    ((ev_head ArmFull.sailThrow; exact ka_throwUserME _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.throw; exact ka_throwME _)),
    ((ev_head MonadLiftT.monadLift; refine ka_liftME _ ?_)),
    ((ev_head MonadLift.monadLift; refine ka_liftME _ ?_)),
    ((ev_head liftM; refine ka_liftME _ ?_)),
    ((ev_head Eq.ndrec_symm; refine ka_castME _ _ ?_)),
    ((ev_head ArmFull.sailWhileFuelM; refine ka_whileME _ _ _ _ (fun _ => ?_) (fun _ => ?_))),
    ((ev_head Functor.map; refine ka_mapME _ _ ?_)),
    ((ev_head ForIn.forIn; refine ka_intForInME _ _ _ (fun _ _ => ?_))),
    (ev_casesOn),
    (ev_cases),
    (ev_known IsaWitness.Std.UserView.Decode.KAAuto),
    ((subst_vars; dsimp -zeta only [Eq.ndrec_symm])),
    (assumption),
    (rfl),
    (decide),
    (split)])

macro "ka_el0_split_replay" : tactic =>
  `(tactic| replay_named [
    (ev_beta),
    (ev_jp),
    (ev_hyp),
    (ev_ka_read_pstate_bind),
    ((ev_head Bind.bind; refine ka_bind ?_ (fun _ => ?_))),
    ((ev_head ite; ka_prune_ite)),
    ((ev_head dite; refine ka_dite (fun _ => ?_) (fun _ => ?_))),
    ((ev_head Pure.pure; exact ka_pure _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact ka_read _)),
    ((ev_head ArmFull.readReg; exact ka_read _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; first
      | exact ka_write _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      | (refine ka_writePState _ ?_ ?_; (first | assumption | rfl); (first | assumption | rfl)))),
    ((ev_head ArmFull.writeReg; first
      | exact ka_write _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      | (refine ka_writePState _ ?_ ?_; (first | assumption | rfl); (first | assumption | rfl)))),
    ((ev_head ArmFull.sailThrow; exact ka_throwUser _)),
    ((ev_head ArmFull.Functions.AArch64_TakeException; exact ka_takeException _ _ _ _)),
    ((ev_head ArmFull.Functions.Hint_Branch; refine ka_hint _ (by intro h; cases h))),
    ((ev_head ArmFull.occLabel; exact ka_occLabel _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.occLabel; exact ka_occLabel_pre _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.logEvent; exact ka_logEvent _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.chooseAt; exact ka_chooseAt _ _)),
    ((ev_head ArmFull.undefined_bitvector_at; exact ka_undefBV _ _)),
    ((ev_head ArmFull.undefined_bool_at; exact ka_undefBool _ _)),
    ((ev_head ArmFull.undefined_int_at; exact ka_undefInt _ _)),
    ((ev_head ArmFull.undefined_nat_at; exact ka_undefNat _ _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_bitvector_at; exact ka_undefBV_pre _
        _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_bool_at; exact ka_undefBool_pre _ _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_int_at; exact ka_undefInt_pre _ _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_nat_at; exact ka_undefNat_pre _ _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeByte; exact ka_writeByte _ _)),
    ((ev_head ArmFull.assert; exact ka_assert _ _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.assert; exact ka_assert _ _)),
    ((ev_head MonadExcept.throw; exact ka_throwNonUser _ (fun _ h => by cases h))),
    ((ev_head MonadExceptOf.throw; exact ka_throwNonUser _ (fun _ h => by cases h))),
    ((ev_head EStateM.throw; exact ka_throwNonUser _ (fun _ h => by cases h))),
    ((ev_head ArmFull.internal_pick_at; exact ka_pick _ _)),
    ((ev_head ArmFull.undefined_range_at; exact ka_range _ _ _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.internal_pick_at; exact ka_pick_pre _ _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.undefined_range_at; exact ka_range_pre _ _ _)),
    ((ev_head Functor.map; refine ka_map _ _ ?_)),
    ((ev_head Eq.ndrec_symm; refine ka_cast _ _ ?_)),
    ((ev_head List.forM; refine ka_forM _ _ (fun _ => ?_))),
    ((ev_head ForIn.forIn; first
      | (refine ka_intForIn _ _ _ (fun _ _ => ?_))
      | (refine ka_forIn _ _ _ (fun _ _ => ?_)))),
    ((ev_head ArmFull.sailWhileFuelM; refine ka_while _ _ _ _ (fun _ => ?_) (fun _ => ?_))),
    ((ev_head IntRange.forIn'.loop; refine ka_intLoop _ _ (fun _ _ _ => ?_) _ _ _)),
    ((ev_head ArmFull.SailME.run; refine ka_runSME _ ?_)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run; refine ka_runSME _ ?_)),
    ((ev_head Bind.bind; refine ka_bindME ?_ (fun _ => ?_))),
    ((ev_head ite; refine ka_iteME (fun _ => ?_) (fun _ => ?_))),
    ((ev_head dite; refine ka_diteME (fun _ => ?_) (fun _ => ?_))),
    ((ev_head Pure.pure; exact ka_pureME _)),
    ((ev_head ArmFull.SailME.throw; exact ka_throwME _)),
    ((ev_head ArmFull.sailThrow; exact ka_throwUserME _)),
    ((ev_head Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.throw; exact ka_throwME _)),
    ((ev_head MonadLiftT.monadLift; refine ka_liftME _ ?_)),
    ((ev_head MonadLift.monadLift; refine ka_liftME _ ?_)),
    ((ev_head liftM; refine ka_liftME _ ?_)),
    ((ev_head Eq.ndrec_symm; refine ka_castME _ _ ?_)),
    ((ev_head ArmFull.sailWhileFuelM; refine ka_whileME _ _ _ _ (fun _ => ?_) (fun _ => ?_))),
    ((ev_head Functor.map; refine ka_mapME _ _ ?_)),
    ((ev_head ForIn.forIn; refine ka_intForInME _ _ _ (fun _ _ => ?_))),
    (ev_casesOn),
    (ev_cases),
    (ev_known IsaWitness.Std.UserView.Decode.KAAuto),
    ((subst_vars; dsimp -zeta only [Eq.ndrec_symm])),
    (assumption),
    (rfl),
    (decide),
    (split)])

end
end IsaWitness.Std.UserView.Decode
