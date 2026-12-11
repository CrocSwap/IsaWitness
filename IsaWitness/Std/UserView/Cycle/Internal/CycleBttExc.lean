/- (a) exception entry: BranchTo with a non-RESET type keeps Branchtypetaken ≠ RESET; segment frames of
AArch64_TakeException's ordinary path (surge E1 cuts). -/
module
public import IsaWitness.Std.UserView.Cycle.Internal.CycleBttAssembly
public import IsaWitness.Std.UserView.Cycle.Defs.CycleBttExc
public import IsaWitness.Std.Arch.Exception.Internal.EntryCuts

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std.Exception
namespace IsaWitness.Std.UserView
open IsaWitness.Std IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

source_projection_frame branchToRest_btt : fun (target : BitVec 64) (b : BranchType) (c : Bool) =>
  branchToRest target b c using bttP
source_projection_frame mz_btt : fun (el : BitVec 2) => MaybeZeroSVEUppers el using bttP
source_projection_frame vo_btt : fun (el : BitVec 2) (off : Int) => voBlock el off using bttP
source_projection_frame spsr_btt : fun (el : BitVec 2) (rec : ExceptionRecord) => spsrBlock el rec using bttP
source_projection_frame seg4pre_btt : fun (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (vo : Int) =>
  seg4pre el rec ret vo using bttP
source_projection_frame head5_btt : fun (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
  (vo : Int) (spsr : BitVec 64) => head5 el rec ret off false false vo spsr using bttP

theorem branchTo_split (target : BitVec 64) (b : BranchType) (c : Bool) :
    (BranchTo target b c : SailM Unit) = (Hint_Branch b >>= fun _ => branchToRest target b c) := by
  simp only [BranchTo, branchToRest]

/-- (a) core: BranchTo with a non-RESET branch type ends (any result) with Branchtypetaken ≠ RESET. -/
theorem branchTo_keeps (target : BitVec 64) (b : BranchType) (hb : b ≠ BranchType.BranchType_RESET) (c : Bool)
    (s : State) : BttNotReset (stateOf ((BranchTo target b c : SailM Unit) s)).regs := by
  rw [branchTo_split]
  show BttNotReset (stateOf (EStateM.bind (Hint_Branch b) (fun _ => branchToRest target b c) s)).regs
  unfold EStateM.bind
  rcases h : Hint_Branch b s with ⟨u, t⟩ | ⟨e, t⟩
  · have ht := hint_branch_ne b hb s t (by rw [h])
    have := branchToRest_btt target b c t
    simp only [bttP] at this
    unfold BttNotReset at *
    rw [this]; exact ht
  · simp [Hint_Branch, writeReg, PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet] at h

/-- A successful run of x ends with Branchtypetaken ≠ RESET, from any start. -/
def OkEndsBtt {α : Type} (x : SailM α) : Prop := ∀ s v t, x s = .ok v t → BttNotReset t.regs

theorem okEnds_bind {α β : Type} {x : SailM α} {f : α → SailM β} (hf : ∀ a, OkEndsBtt (f a)) :
    OkEndsBtt (x >>= f) := by
  intro s v t h
  change EStateM.bind x f s = .ok v t at h
  unfold EStateM.bind at h
  rcases hx : x s with ⟨a, u⟩ | ⟨e, u⟩ <;> rw [hx] at h
  · exact hf a u v t h
  · cases h

theorem okEnds_ite {α : Type} (c : Prop) [Decidable c] {x y : SailM α} (hx : OkEndsBtt x) (hy : OkEndsBtt y) :
    OkEndsBtt (if c then x else y) := by
  split <;> assumption

theorem okEnds_branchTo (target : BitVec 64) (b : BranchType) (hb : b ≠ BranchType.BranchType_RESET) (c : Bool) :
    OkEndsBtt (BranchTo target b c : SailM Unit) := by
  intro s v t h
  have := branchTo_keeps target b hb c s
  rw [h] at this; exact this

theorem p5R_okEnds (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (se f32 : Bool) (vo : Int)
    (spsr : BitVec 64) : OkEndsBtt (p5R el rec ret off se f32 vo spsr) := by
  unfold p5R
  dsimp only
  repeat' (first
    | exact okEnds_branchTo _ _ (by intro h; cases h) _
    | refine okEnds_ite _ ?_ ?_
    | refine okEnds_bind (fun _ => ?_))

theorem post5_okEnds (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (se f32 : Bool) (vo : Int)
    (spsr : BitVec 64) : OkEndsBtt (post5 el rec ret off se f32 vo spsr) := by
  rw [post5_split]
  repeat' (first
    | exact p5R_okEnds _ _ _ _ _ _ _ _
    | refine okEnds_bind (fun _ => ?_))

/-- **(a) exception entry** (ordinary path, surge E1 cuts): when AArch64_TakeException raises its exception from an
entry context with the catch quiet, the final state has Branchtypetaken ≠ RESET (it is EXCEPTION). -/
theorem takeException_btt (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s : State)
    (hc : EntryCtx el s) (hq : CatchQuiet s) (e : exception) (t : State)
    (h : AArch64_TakeException el rec ret off s = .error (.User e) t) : BttNotReset t.regs := by
  obtain ⟨_, _, _, _, _, _, _, _, u5, u6, _, _, _, _, _, _, _, h5, ht, _, _⟩ := takeException_cuts el rec ret off s hc hq e t h
  have := post5_okEnds el _ ret off false false _ _ u5 () u6 h5
  unfold BttNotReset at *; rw [ht]; exact this

end IsaWitness.Std.UserView

