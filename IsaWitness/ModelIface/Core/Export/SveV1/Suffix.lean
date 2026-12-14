/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.P.SveV1.Btt.Spe6
public import IsaWitness.Cycle.Interface.CycleStmt

public section
namespace IsaWitness.Std.UserView.Btt
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.CS
open IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

#suffix_gen ArmFull.Functions.AArch64_ExecutingERETInstr
#suffix_gen ArmFull.Functions.ThisInstrLength
#suffix_gen ArmFull.Functions.AArch32_ITAdvance
#suffix_gen ArmFull.Functions.SSAdvance

theorem execHandlerK (enc : __InstrEnc) (w : BitVec 32) (ex : exception) :
    BttKeep (execHandler enc w ex : SailM Unit) := by
  unfold execHandler
  btt_free

theorem userEndK : BttKeep (userEnd : SailM Unit) := by
  unfold userEnd
  btt_free

theorem toKeeps {α : Type} {p : SailM α} (h : BttKeep p) (t : State) : KeepsBtt p t := by
  intro hb
  have := (bttKeep_iff p).1 h t hb
  revert this
  unfold BttNotReset
  rcases p t with ⟨_, u⟩ | ⟨_, u⟩ <;> exact id

theorem keeps_bindI {α β : Type} {x : SailM α} {f : α → SailM β} {s : State} (hx : KeepsBtt x s)
    (hf : ∀ v t, x s = .ok v t → KeepsBtt (f v) t) : KeepsBtt (x >>= f) s := by
  intro hb
  have h1 := hx hb
  show BttNotReset (Kit.Core.ObservationFrame.stateOf (EStateM.bind x f s)).regs
  unfold EStateM.bind
  revert h1
  rcases hr : x s with ⟨v, t⟩ | ⟨e, t⟩
  · intro h1; exact hf v t hr h1
  · intro h1; exact h1

theorem catchAt {α : Type} {x : SailM α} {h : exception → SailM α} {s : State}
    (hx : KeepsBtt x s) (hh : ∀ e t, KeepsBtt (h e) t) :
    KeepsBtt (sailTryCatch x h) s := by
  intro hb
  have h1 := hx hb
  show BttNotReset (stateOf (PreSail.sailTryCatch x h s)).regs
  simp only [PreSail.sailTryCatch, EStateM.tryCatch]
  revert h1
  rcases x s with ⟨v, t⟩ | ⟨e, t⟩
  · exact id
  · cases e with
    | User u => exact hh u t
    | _ => exact id

theorem suffixKeeps {m : SailM Unit} {s : State}
    (drawn : __InstrEnc × BitVec 32) (kept : KeepsBtt m s) :
    KeepsBtt (do
      sailTryCatch (do
          m
          PMUEvent PMU_EVENT_INST_RETIRED)
        (execHandler drawn.1 drawn.2)
      userEnd) s := by
  refine keeps_bindI (catchAt (keeps_bindI kept ?_) ?_) ?_
  · exact fun _ t _ => toKeeps (BttAuto.ArmFull.Functions.PMUEvent _) t
  · exact fun ex t => toKeeps (execHandlerK _ _ ex) t
  · exact fun _ t _ => toKeeps userEndK t

end IsaWitness.Std.UserView.Btt
