/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveBodyNoME
public import IsaWitness.Chip.GB10.SveBodyRelease
public import IsaWitness.Chip.GB10.PtrueFinishOutcome
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import IsaWitness.Std.Forms.Sve.Ptrue.Binding
import IsaWitness.Std.Forms.Sve.Ptrue.Decode

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Ptrue IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false

theorem gb10_ptrue_release {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : RegistryV2.Ready ptrue s) (step : StepReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    CntdTerminal (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  gb10_sve_release ptrue (encode x) s ready step latch matched
    (k := fun vl => finish (destination x) vl (width x) x.pattern) (binding x) (decode_eq x) (fun vl => ptrue_finish_terminal x vl)

theorem gb10_ptrue_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : RegistryV2.Ready ptrue s) (off : Debug.Off s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  gb10_sve_noME ptrue (encode x) s ready off latch matched
    (k := fun vl => finish (destination x) vl (width x) x.pattern) (binding x) (decode_eq x) (fun vl => ptrue_finish_terminal x vl)

theorem gb10_ptrue_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : RegistryV2.Ready ptrue s) (step : StepReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  (gb10_ptrue_release x s ready step latch matched).2

end IsaWitness.Chip.GB10
end
