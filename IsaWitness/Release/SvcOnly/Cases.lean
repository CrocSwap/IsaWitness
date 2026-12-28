/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.Kinds
public import IsaWitness.Release.SvcOnly.BranchTarget
public import IsaWitness.Release.SvcOnly.Write
public import IsaWitness.Release.SvcOnly.ReadPair
public import IsaWitness.Release.SvcOnly.WritePair
public import IsaWitness.Release.SvcOnly.Monitor
public import IsaWitness.Release.SvcOnly.Atomic
public import IsaWitness.Release.SvcOnly.Ls64
public import IsaWitness.Release.SvcOnly.Misc
public import IsaWitness.Release.SvcOnly.Pac
public import IsaWitness.Release.SvcOnly.Timed

@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception
open IsaWitness.ModelIface.Model IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Export.InstructionFacts IsaWitness.Release.Export.Faults
open IsaWitness.Cycle.Proof.User.Effects

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace IsaWitness.Release.Export.SvcOnly

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

private theorem nonSvcCalls_append {W : Footprint} {sX : State} {xs ys : List CallKind}
    (hx : NonSvcCalls W xs sX) (hy : NonSvcCalls W ys sX) :
    NonSvcCalls W (xs ++ ys) sX := by
  intro α a u hk
  rcases List.mem_append.mp hk with h | h
  · exact hx a u h
  · exact hy a u h

def systems : List CallKind := [.sys, .sysInstr128, .userSys]

private def basic : List CallKind :=
  [.branchTargetException] ++ [.spAlignmentFault] ++ [.read] ++ [.write] ++
  [.readP] ++ [.writeP] ++ [.atomic] ++
  [.fpAccessTrap, .systemAccessTrap, .softwareBreakpoint, .alignmentAbort] ++
  [.debug, .barrier, .failDsbTransaction, .gcsPush, .gcsPop, .defect .ldxpOverlap128]

private theorem partition : ∀ k ∈ otherKinds, k ∈ basic ∨ k ∈ systems ∨
    k = .takeException ∨ k = .pac ∨ k = .profile ∨ k = .timedWait ∨
    k ∈ [CallKind.load64B, .store64B, .store64BRet] ∨
    k ∈ [CallKind.setExclusive, .exclusivePass] := by decide +kernel

theorem covered {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {sF sX sExec : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (H : S3HypFullG fullInventory inv s c acc)
    (reach : ReachExec s sF sX drawn w)
    (form : ExecForm real inv w sX sExec d cs) (ns : SvcDecode.IsSvcWord w = false)
    {k : CallKind} (hk : k ∈ d.witness.effects.calls)
    (nSys : k ∉ systems) (nd : k ≠ .takeException) :
    NonSvcCalls (censusWritesFp d.witness) [k] sX := by
  have facts : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  have fp := (facts.census_enc_v2 inv s c acc H _ _ d.inInv).1
  have back := (facts.reachExec_execInv H reach).2.1
  have mem := facts.memPremises_reachExec H reach H.memCfg
  have ctx := (formGapCtx H reach form).1
  have dis := fp.2.2.2.1
  have ks := otherKinds_of_form (H.invCanon _ _ d.inInv) form ns
  intro α a u ha hi hq
  rcases partition k (ks k hk) with b | sy | dr | rfl | rfl | rfl | ls | mon
  · have all : NonSvcCalls (censusWritesFp d.witness) basic sX :=
      nonSvcCalls_append (nonSvcCalls_append (nonSvcCalls_append (nonSvcCalls_append
      (nonSvcCalls_append (nonSvcCalls_append (nonSvcCalls_append (nonSvcCalls_append
        bti_nonSvcCalls sp_nonSvcCalls) (read_nonSvcCalls back mem)) (write_nonSvcCalls back mem))
        (readP_nonSvcCalls back mem)) (writeP_nonSvcCalls back mem))
        (atomic_nonSvcCalls ctx fp.2.2)) guards_nonSvcCalls) misc_nonSvcCalls
    exact all a u (by rwa [List.mem_singleton.mp ha]) hi hq
  · exact absurd sy nSys
  · exact absurd dr nd
  · exact pac_nonSvcCalls ctx dis
      (List.mem_insert_of_mem (List.mem_append_right _ (rc_mem_callWrites hk))) a u ha hi hq
  · exact profile_nonSvcCalls fp hk a u ha hi hq
  · exact timed_nonSvcCalls fp hk a u ha hi hq
  · exact ls64_nonSvcCalls (d := d) H reach ls hk a u ha hi hq
  · refine monitor_nonSvcCalls (ks := [k]) dis back mem (by simpa using mon) ?_ a u ha hi hq
    intro h
    have set : CallKind.setExclusive ∈ d.witness.effects.calls := (List.mem_singleton.mp h) ▸ hk
    exact List.mem_insert_of_mem (List.mem_append_right _ (monitor_mem_callWrites set))

/-- The actual program must supply a synchronous non-SVC record for a direct entry. -/
def directArg : ∀ {α : Type}, State → Call α → Prop
  | _, _, .exc (.takeException _ rec _ _) =>
      rec.exceptype ≠ .Exception_SupervisorCall ∧ rec.exceptype ≠ .Exception_IRQ ∧
      rec.exceptype ≠ .Exception_FIQ
  | _, _, _ => True

def callPost {α : Type} (W : Footprint) (sX u : State) (a : Call α) : Prop :=
  (¬ PartTakenTerm a → RunOK2 (ExecInvW W sX) (ExecW sX) NonSvcExit (a.run u)) ∧
  (PartTakenTerm a → RunOK2 (ExecW sX) (ExecW sX) NonSvcExit (a.run u))

theorem direct_nonSvc {W : Footprint} {x u : State} {α : Type} {a : Call α}
    (hk : a.kind = .takeException) (hi : ExecInvW W x u) (q : ErrorCallQ u a)
    (arg : directArg u a) : callPost W x u a := by
  cases a with
  | exc e =>
    cases e with
    | takeException el rec ret off =>
      have pre : PartTakenQ u (.exc (.takeException el rec ret off)) := q.scope
      have ready := hi.1.1.1
      obtain ⟨ns, ni, nf⟩ := arg
      obtain ⟨t, run, h⟩ := entry_nonSvc u el rec ret off ns ni nf ready hi.1.1.2.1 (by
        rcases pre with normal | extra
        · obtain ⟨target, kind, pa, _⟩ := normal
          rcases target with rfl | ⟨rfl, en⟩
          · exact ⟨.inl rfl, rfl, fun h => absurd h (by decide), kind, pa⟩
          · exact ⟨.inr (.inl rfl), availableEL2 en, fun _ => en, kind, pa⟩
        · rcases extra with ⟨rfl, _, kind, pa, _⟩ | ⟨rfl, _, kind, pa, _⟩ <;>
            exact ⟨.inr (.inr rfl), ready.2.2.1, fun h => absurd h (by decide), kind, pa⟩)
      exact ⟨fun _ => runOK2_of_taken_nonSvc run h, fun _ => runOK2_of_taken_nonSvc run h⟩
    | _ => cases hk
  | mem op => cases op <;> cases hk
  | sys op => cases op <;> cases hk
  | userSys op => cases op <;> cases hk
  | _ => cases hk

end IsaWitness.Release.Export.SvcOnly
