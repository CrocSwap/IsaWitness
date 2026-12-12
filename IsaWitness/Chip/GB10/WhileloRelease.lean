/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveBodyNoME
public import IsaWitness.Chip.GB10.SveBodyRelease
public import IsaWitness.Chip.GB10.WhileloFinishOutcome
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import IsaWitness.Std.Forms.Sve.Whilelo.Binding
import IsaWitness.Std.Forms.Sve.Whilelo.Decode

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Whilelo IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false

theorem gb10_whilelo_release {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : RegistryV2.Ready whilelo s) (step : StepReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    CntdTerminal (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  gb10_sve_release whilelo (encode x) s ready step latch matched
    (k := fun vl => finish (destination x) vl (width x) (rsize x) x.rn x.rm) (binding x) (decode_eq x) (whilelo_finish_terminal x)

theorem gb10_whilelo_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : RegistryV2.Ready whilelo s) (off : Debug.Off s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  gb10_sve_noME whilelo (encode x) s ready off latch matched
    (k := fun vl => finish (destination x) vl (width x) (rsize x) x.rn x.rm) (binding x) (decode_eq x) (whilelo_finish_terminal x)

theorem gb10_whilelo_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : RegistryV2.Ready whilelo s) (step : StepReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  (gb10_whilelo_release (real := real) x s ready step latch matched).2

end IsaWitness.Chip.GB10
end
