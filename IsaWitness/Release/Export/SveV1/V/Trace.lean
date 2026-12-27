/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.V.Events
public import IsaWitness.Release.Export.UserSvePhase
public import IsaWitness.Release.Export.UserSveReady
public import IsaWitness.Release.Export.UserSveMatched
public import IsaWitness.Release.Export.UserSveFetch

public section
open IsaWitness.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Leak
open IsaWitness.ModelIface.Step.Leak.L3A
set_option autoImplicit false
set_option maxRecDepth 16000
variable {real : Type} [SailReal real] {w : BitVec 32} {s f x : State}
  {c : Translate.Cfg} {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}

theorem reachedRegisterEvents (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s f x drawn w) (k : DeltaKey) (key : RegisterKey k)
    (hit : w &&& k.desc.mask = k.desc.value) :
    let z := resultState ((__DecodeExecute (real := real) .__A64 w : SailM Unit) x)
    z.events = x.events ∧ z.mem = x.mem ∧ z.tags = x.tags := by
  obtain ⟨mt, enc⟩ := reachedMatch H matched reach
  exact registerFrameLog key hit ((reachedReady H reach).1 k) (reachedPhase H reach).1 enc mt

end IsaWitness.Std.SveV1
