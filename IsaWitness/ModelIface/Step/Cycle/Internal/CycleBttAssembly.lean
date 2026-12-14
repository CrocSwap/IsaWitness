/- BttPreserved assembly: the user body keeps Branchtypetaken ≠ RESET. Proved pieces are the B1
    frames
(CycleBtt); the parts owned elsewhere enter as named hypotheses:
  hFetch   : __FetchInstr fault path (exception entry, OPEN (a))
  hDec     : the form decode-execute
      (B2 bttKept from the hw-1 generator + 14 branch value lemmas via hint_branch_ne)
  hHandler : execHandler (exception entry, OPEN (a))
  hEnd     : userEnd at the post-decode state
      (userEnd_keeps + Debug.Off preserved, hw-1 offKept, OPEN (b)). -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleBtt
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleUsable
public import IsaWitness.ModelIface.Step.CycleBttAssemblyDefs
import IsaWitness.ModelIface.Step.CycleBttAssemblyDefs
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView
open IsaWitness.Std IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
open IsaWitness.Std.UserView.StepInt
noncomputable section
variable {real : Type} [SailReal real]

theorem keeps_of_frame {α : Type} {x : SailM α} (h : Preserves bttP x)
    (t : State) : KeepsBtt x t := by
  intro hb; have := h t; simp only [bttP] at this; unfold BttNotReset at *; rw [this]; exact hb

theorem keeps_bind {α β : Type} {x : SailM α} {f : α → SailM β} {s : State} (hx : KeepsBtt x s)
    (hf : ∀ v t, BttNotReset t.regs → KeepsBtt (f v) t) : KeepsBtt (x >>= f) s := by
  intro hb
  have h1 := hx hb
  show BttNotReset (stateOf (EStateM.bind x f s)).regs
  unfold EStateM.bind
  revert h1
  rcases x s with ⟨v, t⟩ | ⟨e, t⟩
  · intro h1; exact hf v t h1 h1
  · intro h1; exact h1

theorem keeps_tryCatch {α : Type} {x : SailM α} {h : exception → SailM α} {s : State}
    (hx : KeepsBtt x s) (hh : ∀ e t, BttNotReset t.regs → KeepsBtt (h e) t) :
    KeepsBtt (sailTryCatch x h) s := by
  intro hb
  have h1 := hx hb
  show BttNotReset (stateOf (PreSail.sailTryCatch x h s)).regs
  simp only [PreSail.sailTryCatch, EStateM.tryCatch]
  revert h1
  rcases x s with ⟨v, t⟩ | ⟨e, t⟩
  · intro h1; exact h1
  · intro h1
    cases e with
    | User u => exact hh u t h1 h1
    | _ => exact h1

theorem userEnd_keeps (t : State) (hoff : Debug.Off t) : KeepsBtt userEnd t := by
  intro hb; have := userEnd_btt t hoff; simp only [bttP] at this; unfold BttNotReset at *; rw
      [this]; exact hb

theorem userPrefix_keeps (s : State) (hz : EdesrZero s.regs) : KeepsBtt userPrefix s := by
  intro hb; have := userPrefix_btt s hz; simp only [bttP] at this; unfold BttNotReset at *; rw
      [this]; exact hb

/-- **BttPreserved, user body** (assembly): under StepReady the user instruction body keeps
    Branchtypetaken ≠ RESET,
given the four named pieces. -/
theorem userBody_btt (s : State) (hr : StepReady s)
    (hFetch : ∀ pc t, KeepsBtt (__FetchInstr pc) t)
    (hDec : ∀ e w t, KeepsBtt (__DecodeExecute e w) t)
    (hHandler : ∀ (d : __InstrEnc × BitVec 32) ex t, KeepsBtt (execHandler d.1 d.2 ex) t)
    (hEnd : ∀ t, KeepsBtt userEnd t) :
    BttNotReset (stateOf ((userBody : SailM Unit) s)).regs := by
  refine (?_ : KeepsBtt userBody s) hr.btt
  unfold userBody
  refine keeps_bind (userPrefix_keeps s hr.cycle.edesrZero) (fun d t _ => ?_)
  refine keeps_bind (keeps_tryCatch ?_ (fun ex t' _ => hHandler d ex t')) (fun _ t' _ => hEnd t')
  refine keeps_bind (keeps_of_frame userFetchAddr_btt t) (fun pc t1 _ => ?_)
  refine keeps_bind (hFetch pc t1) (fun f t2 _ => ?_)
  refine keeps_bind (keeps_of_frame (userMid_btt f.1 f.2) t2) (fun _ t3 _ => ?_)
  refine keeps_bind (hDec f.1 f.2 t3) (fun _ t4 _ => ?_)
  exact keeps_of_frame (pmuEvent_btt _) t4

end
end IsaWitness.Std.UserView

