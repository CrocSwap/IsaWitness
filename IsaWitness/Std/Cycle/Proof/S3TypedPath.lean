module
public import IsaWitness.Std.Cycle.Proof.S3TypedSingle
public import IsaWitness.Std.Cycle.Proof.S3TypedMonitor
public import IsaWitness.Std.Cycle.Proof.S3CensusFp
import all IsaWitness.Std.Cycle.Proof.S3SeeClean
import all IsaWitness.Std.Cycle.Proof.S3SeeRetry
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3Exact.Defs
import all IsaWitness.Std.Cycle.Kit.Receipt.Defs.ReadAbort

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false
public section

/-- Successful paths with the local conditions used by the S3 execution invariant.
Only writes that actually occur must be covered by W. -/
inductive Path (W : Footprint) : State → State → Prop where
  | refl (s : State) : Path W s s
  | trans {s u t} : Path W s u → Path W u t → Path W s t
  | pure {s t} : Unchanged s t → t.regs = s.regs → Path W s t
  | user {s t} (h : Unchanged s t) (fp : Footprint) (g : Regs → Regs)
      (fr : fp.Frames g) (hu : ∀ l ∈ fp, isUserContentFootprintLoc l = true)
      (hc : CensusSet W (fun _ => g) fp)
      (hd : ∀ r ∈ Exception.Iesb.entryReadLocs, ∀ l ∈ fp, LocAlg.overlap r l = false)
      (hr : t.regs = g s.regs) : Path W s t
  | see {s t} (h : Unchanged s t) (k : Int) (hw : Loc.bInt .SEE ∈ W)
      (hr : t.regs = Register.SEE.set k s.regs) : Path W s t
  | setExclusive {s t va} {n : Nat} (width : SizeOK n) (mon : Loc.bBool .__ExclusiveMonitorSet ∈ W)
      (hr : AArch64_SetExclusiveMonitors va (n : Int) s = .ok () t) : Path W s t
  | exclusivePass {s t va b} {n : Nat} (width : SizeOK n)
      (hr : AArch64_ExclusiveMonitorsPass va (n : Int) s = .ok b t) : Path W s t
  | read {s t va n acc aligned pair} {v : BitVec (n * 8)}
      (a : Access va n acc false) (data : DataLoadAcc acc) (hp : pair = true → n = 8 ∨ n = 16)
      (hq : inQuantity16 va n) (ord : (acc.acqsc || acc.acqpc || acc.relsc) = true → aligned = true)
      (hr : AArch64_MemSingle_read__1 va n acc aligned pair s = .ok v t) : Path W s t
  | write {s t va n acc aligned pair} {v : BitVec (n * 8)}
      (a : Access va n acc true) (data : DataStoreAcc acc) (hp : pair = true → n = 8 ∨ n = 16)
      (hq : inQuantity16 va n) (ord : (acc.acqsc || acc.acqpc || acc.relsc) = true → aligned = true)
      (hr : AArch64_MemSingle_set__1 va n acc aligned pair v s = .ok () t) : Path W s t

variable {W : Footprint} {sX s t : State}

theorem Path.reach (p : Path W s t) : Reach s t := by
  induction p with
  | refl => exact .refl _
  | trans _ _ i j => exact i.trans j
  | pure h r => exact .one (.pure h r)
  | user h fp g f u _ _ r => exact .one (.user h fp g f u r)
  | see h k _ r => exact .one (.see h k r)
  | setExclusive w _ r => exact .one (.setExclusive w r)
  | exclusivePass w r => exact .one (.exclusivePass w r)
  | read a _ _ _ _ r => exact .single (.read a r)
  | write a _ _ _ _ r => exact .single (.write a r)

theorem Path.exec (p : Path W s t) (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : MemPremises sX) (inv : ExecInvW W sX s) :
    ExecInvW W sX t ∧ t.tags = s.tags := by
  have disj := hw.2.1
  induction p with
  | refl => exact ⟨inv,rfl⟩
  | trans _ _ i j =>
    obtain ⟨mid,h⟩ := i inv
    obtain ⟨last,g⟩ := j mid
    exact ⟨last,g.trans h⟩
  | pure h r => exact ⟨h.exec r inv,h.tags⟩
  | user h fp g f _ c d r =>
    have next := execInvW_set_census W disj (fun _ => g) fp c d (fun _ => f) _ inv
    refine ⟨execInvW_same ?_ ?_ ?_ next,h.tags⟩
    · exact r
    · exact h.mem
    · exact h.tags
  | see h k cov r =>
    have hc : CensusSet W (fun _ => Register.SEE.set k) [.bInt .SEE] := by
      refine ⟨?_,.inl ?_⟩
      · simpa using cov
      · intro l hl
        rw [List.mem_singleton] at hl
        subst l
        exact List.mem_append_right _ (.head _)
    have next := execInvW_set_census W disj _ _ hc see_disj_entry (fun _ => see_frames k) _ inv
    refine ⟨execInvW_same ?_ ?_ ?_ next,h.tags⟩
    · exact r
    · exact h.mem
    · exact h.tags
  | setExclusive w mon r =>
    obtain ⟨next,_,tag⟩ := setExclusive_exec hw disj mon ha ram mem inv w r
    exact ⟨next,tag⟩
  | exclusivePass w r =>
    obtain ⟨next,_,tag⟩ := exclusivePass_exec hw ha ram mem inv w r
    exact ⟨next,tag⟩
  | read a data hp hq ord r => exact a.read_exec hw ha ram mem inv data hp hq ord r
  | write a data hp hq ord r => exact a.write_exec hw ha ram mem inv data hp hq ord r

theorem Path.skip (W : Footprint) (s : State) (ks : List Nat) : Path W s (skipState ks s) := by
  induction ks generalizing s with
  | nil => exact .refl _
  | cons k ks ih => exact .trans (u := bumpState k s) (.pure ⟨rfl,rfl,rfl⟩ rfl) (ih (bumpState k s))

theorem path_sat (W : Footprint) (s : State) :
    ∃ t, Path W s t ∧ Reach s t ∧ Unchanged s t := by
  have p := Path.skip W s [1,2]
  exact ⟨_,p,p.reach,⟨rfl,rfl,rfl⟩⟩

end
end IsaWitness.Std.Leak.TypedMem
