/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.WhileloFinishValue
import all IsaWitness.Std.Forms.Sve.Write.Store
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Chip.GB10.WhileloStageOneEffect
import all IsaWitness.Chip.GB10.SveExactPath
public import IsaWitness.Chip.GB10.WhileloWrite
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Kit.AddSubImm.Core.Defs
import all IsaWitness.Std.Model.BtiStep
import IsaWitness.Std.Base.Draw
public import IsaWitness.Chip.GB10.CntbStageOnePc
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Chip.GB10.SveCntdOutcome
import all IsaWitness.Chip.GB10.ReleaseFpEntryOutcome
public import IsaWitness.Chip.GB10.SveSeeProfile
public import IsaWitness.Chip.GB10.SvePathProfile
public import IsaWitness.Chip.GB10.SveEodProfile
public import IsaWitness.Chip.GB10.WhileloSelectedRelease
import IsaWitness.Std.Forms.Sve.Whilelo.Encode
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SeeRetry
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
public import IsaWitness.Chip.GB10.SveV2DecodeOutcome
public import IsaWitness.Chip.GB10.WhileloExecuteOutcome
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public import IsaWitness.Std.Forms.Sve.Whilelo.Binding
import IsaWitness.Std.Forms.Sve.Whilelo.Decode
import all IsaWitness.Chip.GB10.ReleaseSystemOutcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Forms.Sve.Whilelo.Body
import all IsaWitness.Std.Base.Run.Defs

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Whilelo IsaWitness.Std.SveAccess IsaWitness.Std.SimdAccess
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000

open Cycle Cycle.Proof SimdLength

open Forms.Sve
theorem gb10_whilelo_pattern_value {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some whileloKey) (ready : Ready whilelo s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (_inv : ExecInvW [] s s) (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .ok () z) :
    ∃ (x : Fields) (u : State), encode x = q.word ∧
    u.regs = Register.SEE.set whilelo.seeIndex s.regs ∧ u.mem = s.mem ∧
    let vl := (lengthAt s.regs).toNat
    let w := width x
    let r := rsize x
    let pd := destination x
    let rn := x.rn
    let rm := x.rm
    let n := Sail.Int.toNatChecked (Int.ediv vl 8)
    let lanes := Sail.Int.toNatChecked (Int.ediv vl w)
    let size := Sail.Int.toNatChecked (Int.ediv w 8)
    let a := bumpState 5232 u
    let b := skipState (List.replicate lanes 5233) a
    ∃ (init : BitVec n) (zero : Bool),
      let v := generate lanes size (operand r rn u.regs) (operand r rm u.regs) init
      let nz := flags (Sail.BitVec.castWidth (Ones (n := n))) v w
      let d := {b with regs := Forms.AddSubImm.setNZCV nz b.regs}
      let c := BtiStep.bumpsState (lengthSites (streaming d.regs) d.regs) d
      (Undef.bits n).run (nextLabel 5232 u) a = .ok init a ∧
      Undef.bool.run (nextLabel 514 c) (bumpState 514 c) = .ok zero (bumpState 514 c) ∧
      z.regs = Write.updateP pd (Write.predicateValue (u.regs._P.get pd) v zero)
        (Forms.AddSubImm.setNZCV nz u.regs) := by
  obtain ⟨active,_⟩ := sve_selected_word q whilelo
    (List.mem_cons_self ..) sel ready
  obtain ⟨x,eq⟩ := encode_onto q.word active.2
  rw [← eq] at ran
  let t := {s with regs := Register.SEE.set whilelo.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := v2_see_config ready _
  have enc : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have ph : CycleExecReady t := cycleExecReady_see s whilelo.seeIndex phase
  let bti := featureAt t.regs .FEAT_BTI
  have out := gb10_whilelo_execute_outcome x bti t cfg ph enc matched
  have route := ((binding x).dispatch real s.regs._PC.toNat s (decide_eq_true ready.seeLt)).trans
    (decode_eq x t bti cfg rfl)
  have clean : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s) := by
    rw [route]
    exact out.2.1
  rw [decodeExecute_eq_of_noSee (encode x) s ((cycleExecReady_iff s).1 phase).1.off clean,route] at ran
  let k := fun vl => finish (destination x) vl (width x) (rsize x) x.rn x.rm
  obtain ⟨u,ur,mem,_,ok⟩ := length_finish_frame k bti t cfg ph enc matched ran
  refine ⟨x,u,eq,ur,mem,?_⟩
  have value := whilelo_finish_value _ _ _ _ _ _ u z ok
  exact value

end IsaWitness.Chip.GB10
end
