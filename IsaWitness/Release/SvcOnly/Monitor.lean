/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.Read
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import IsaWitness.Cycle.Export.S3CallSub
public import IsaWitness.Release.Export.UserReadAlignProjection
public import IsaWitness.Release.Export.ErrorCallScope

@[expose] public section
open IsaWitness.Release.Export.Faults (ErrorCallQ)
open IsaWitness.Release.Export.Proof.Effects (ErrorCalls TakenRegs)
noncomputable section
open IsaWitness.Cycle.Proof.User.Faults
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.Mem.Store
open IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects
open IsaWitness.Release.Export.Faults IsaWitness.Release.Instruction.Syndrome
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Release.Export.InstructionFacts IsaWitness.Release.Instruction.Lanes
namespace IsaWitness.Release.Export.SvcOnly
local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
set_option autoImplicit false
private theorem monitorAlt
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    {sX t : State} {va : BitVec 64} {acc : Translate.Access} {c : Translate.Cfg}
    {alt : Translate.Alt}
    (hTI : TakenInv sX t) (hcfgX : Translate.cfgAt sX va = some c)
    (halt : alt ∈ (Translate.translate c (Translate.memOf t) acc va).alts) :
    TakenInv sX { t with mem := Translate.applyUpdate c.ee t.mem alt.update } := by
  cases hu : alt.update with
  | none =>
    exact takenInv_congr' (e := t) (by simp [Translate.applyUpdate]) rfl hTI
  | some upd =>
    exact takenInv_update_at' hTI hcfgX halt hu rfl (by simp)

theorem monitor_nonSvcCalls {ks : List CallKind} {W : Footprint} {r : State}
    (dis : W.Pairwise Exception.Disj) (back : DataMemoryBacked r) (mem : Mem.Store.MemPremises r)
    (sub : ∀ k ∈ ks, k ∈ [CallKind.setExclusive, .exclusivePass])
    (mon : CallKind.setExclusive ∈ ks → Loc.bBool .__ExclusiveMonitorSet ∈ W) :
    NonSvcCalls W ks r := by
  have leaves := s3V2Leaves_of_remaining
  have hCS : IsaWitness.ModelIface.Step.S3CallSub.Facts := inferInstance
  intro α a u hk hi hq
  have member := hk
  replace hk := sub _ hk
  cases a with
  | mem op =>
    cases op with
    | setExclusive va size =>
      have mon := mon member
      obtain ⟨_, n, c, rfl, bound, scope, memory, sec⟩ :=
        (leaves.memExclusiveArgs_gap va size dis back mem hi).1 mon hq.scope
      have start := execInvW_setExclusiveMonitor' dis mon hi
      have cfg : Translate.cfgAt r va = some c := (start.1.1.2.2.2.2.1 va).symm.trans scope.cfg
      have res := hCS.setExclusive_step (Inv := ExecInvW W r) (Done := NonSvcExit)
        scope memory sec bound
        (fun z alt member hr hm ht =>
          execInvW_of_sameRegs_takenInv' start hr
            (takenInv_congr' (e := { monitorSetState u with
              mem := Translate.applyUpdate c.ee (monitorSetState u).mem alt.update })
              hm ht (monitorAlt start.1.1.2.2.2.2.2 cfg member)))
        (fun before hr _ _ => by
          obtain ⟨t, run, term⟩ := alignmentAbort_taken_with_terminal _ va rfl
            (read_terminal start.1.1
              (acc := monitorAccess .MemOp_LOAD (monitorSetState u)) rfl before hr)
          exact ⟨t, run, readTerminal_nonSvc term⟩)
      rcases res with ⟨v, t, run, inv⟩ | ⟨t, run, done⟩
      · change (Call.mem (.setExclusive va n)).run u = _ at run
        rw [run]
        exact ⟨fun _ => inv, fun _ => inv.1.1⟩
      · change (Call.mem (.setExclusive va n)).run u = _ at run
        rw [run]
        constructor <;> intro _ <;> exact ⟨by simp [AllowedExc, IsExceptionTaken], done⟩
    | exclusivePass va size =>
      obtain ⟨n, c, rfl, bound, scope, memory, sec⟩ :=
        (leaves.memExclusiveArgs_gap va size dis back mem hi).2 hq.scope
      have start := hi
      have cfg : Translate.cfgAt r va = some c := (start.1.1.2.2.2.2.1 va).symm.trans scope.cfg
      have res := hCS.exclusivePass_step (Inv := ExecInvW W r) (Done := NonSvcExit)
        scope memory sec bound
        (fun z alt member hr hm ht =>
          execInvW_of_sameRegs_takenInv' start hr
            (takenInv_congr' (e := { u with
              mem := Translate.applyUpdate c.ee u.mem alt.update })
              hm ht (monitorAlt start.1.1.2.2.2.2.2 cfg member)))
        (fun before hr _ _ => by
          obtain ⟨t, run, term⟩ := alignmentAbort_taken_with_terminal _ va rfl
            (read_terminal start.1.1
              (acc := monitorAccess .MemOp_STORE u) rfl before hr)
          exact ⟨t, run, readTerminal_nonSvc term⟩)
        (fun z alt fault _ hr _ _ shape access => by
          obtain ⟨t, run, term⟩ := read_terminal start.1.1
            (acc := monitorAccess .MemOp_STORE u) rfl z hr va fault z shape access rfl
          exact ⟨t, run, readTerminal_nonSvc term⟩)
      rcases res with ⟨v, t, run, inv⟩ | ⟨t, run, done⟩
      · change (Call.mem (.exclusivePass va n)).run u = _ at run
        rw [run]
        exact ⟨fun _ => inv, fun _ => inv.1.1⟩
      · change (Call.mem (.exclusivePass va n)).run u = _ at run
        rw [run]
        constructor <;> intro _ <;> exact ⟨by simp [AllowedExc, IsExceptionTaken], done⟩
    | _ => simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

end IsaWitness.Release.Export.SvcOnly
