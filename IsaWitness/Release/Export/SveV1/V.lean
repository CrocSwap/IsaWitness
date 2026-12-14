/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.P
public import IsaWitness.Release.Export.SveV1.Step
public import IsaWitness.Forms.Export.SveV1.V
public import IsaWitness.ModelIface.Step.Export.SveV1.V

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.UserView IsaWitness.Std.UserView.LocAlg
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open IsaWitness.Forms.Impl.Forms.Sve.Cntb in
theorem cntbProjection {w : BitVec 32} (hit : w &&& DeltaKey.cntb.desc.mask =
    DeltaKey.cntb.desc.value)
    {V : List Loc} (I : Interp V program.calls) (handler : @I.H = (fun {_} c => c.run))
    (reads : ∀ l ∈ program.reads, l ∈ V) (hov : OverlapOK V program.writes)
    (s t : State) (rs : Ready .cntb s) (rt : Ready .cntb t)
    (bti : featureAt s.regs .FEAT_BTI = featureAt t.regs .FEAT_BTI)
    (agree : Agree V s.regs t.regs) (related : I.M s t)
    (real : Type) [SailReal real] (pc pc' : Int) :
    ResRel V I.M ((__DecodeA64 (real := real) pc w : SailM Unit) s)
      ((__DecodeA64 (real := real) pc' w : SailM Unit) t) := by
  haveI := stepSupplier
  exact decodeProjection cntbFacts framesOk shape hit I handler reads hov s t rs rt bti agree
    related real pc pc'

open IsaWitness.Forms.Impl.Forms.Sve.Dup in
theorem dupProjection {w : BitVec 32} (hit : w &&& DeltaKey.dup.desc.mask =
    DeltaKey.dup.desc.value)
    {V : List Loc} (I : Interp V program.calls) (handler : @I.H = (fun {_} c => c.run))
    (reads : ∀ l ∈ program.reads, l ∈ V) (hov : OverlapOK V program.writes)
    (s t : State) (rs : Ready .dup s) (rt : Ready .dup t)
    (bti : featureAt s.regs .FEAT_BTI = featureAt t.regs .FEAT_BTI)
    (agree : Agree V s.regs t.regs) (related : I.M s t)
    (real : Type) [SailReal real] (pc pc' : Int) :
    ResRel V I.M ((__DecodeA64 (real := real) pc w : SailM Unit) s)
      ((__DecodeA64 (real := real) pc' w : SailM Unit) t) := by
  haveI := stepSupplier
  exact decodeProjection dupFacts framesOk shape hit I handler reads hov s t rs rt bti agree
    related real pc pc'

open IsaWitness.Forms.Impl.Forms.Sve.Ptrue in
theorem ptrueProjection {w : BitVec 32} (hit : w &&& DeltaKey.ptrue.desc.mask =
    DeltaKey.ptrue.desc.value)
    {V : List Loc} (I : Interp V program.calls) (handler : @I.H = (fun {_} c => c.run))
    (reads : ∀ l ∈ program.reads, l ∈ V) (hov : OverlapOK V program.writes)
    (s t : State) (rs : Ready .ptrue s) (rt : Ready .ptrue t)
    (bti : featureAt s.regs .FEAT_BTI = featureAt t.regs .FEAT_BTI)
    (agree : Agree V s.regs t.regs) (related : I.M s t)
    (real : Type) [SailReal real] (pc pc' : Int) :
    ResRel V I.M ((__DecodeA64 (real := real) pc w : SailM Unit) s)
      ((__DecodeA64 (real := real) pc' w : SailM Unit) t) := by
  haveI := stepSupplier
  exact decodeProjection ptrueFacts framesOk shape hit I handler reads hov s t rs rt bti agree
    related real pc pc'

open IsaWitness.Forms.Impl.Forms.Sve.Whilelo in
theorem whileloProjection {w : BitVec 32} (hit : w &&& DeltaKey.whilelo.desc.mask =
    DeltaKey.whilelo.desc.value)
    {V : List Loc} (I : Interp V program.calls) (handler : @I.H = (fun {_} c => c.run))
    (reads : ∀ l ∈ program.reads, l ∈ V) (hov : OverlapOK V program.writes)
    (s t : State) (rs : Ready .whilelo s) (rt : Ready .whilelo t)
    (bti : featureAt s.regs .FEAT_BTI = featureAt t.regs .FEAT_BTI)
    (agree : Agree V s.regs t.regs) (related : I.M s t)
    (real : Type) [SailReal real] (pc pc' : Int) :
    ResRel V I.M ((__DecodeA64 (real := real) pc w : SailM Unit) s)
      ((__DecodeA64 (real := real) pc' w : SailM Unit) t) := by
  haveI := stepSupplier
  exact decodeProjection whileloFacts framesOk shape hit I handler reads hov s t rs rt bti agree
    related real pc pc'

end IsaWitness.Std.SveV1
