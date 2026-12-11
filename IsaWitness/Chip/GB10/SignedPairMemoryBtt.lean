/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ScalarPairDecodeBtt
public import IsaWitness.Chip.GB10.LdpswLiveness
import all IsaWitness.Chip.GB10.LdpswLiveness
public import IsaWitness.Std.UserView.Decode.Memory.Internal.LdpswNoME
public import IsaWitness.Chip.GB10.GprPairLiveness

import IsaWitness.Std.UserView.Decode.Memory.Internal.LoadCross
import all IsaWitness.Chip.GB10.GprPairLiveness
import all IsaWitness.Chip.GB10.GprLoadLiveness
import all IsaWitness.Chip.GB10.ReleaseReadBacking
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdpswNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PairNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
import all IsaWitness.Std.Kit.Memory.Internal.AccDesc
public import IsaWitness.Chip.GB10.GprPairBranchScope

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.LdstKit IsaWitness.Std.Mem
open IsaWitness.Std.Forms.LoadStore.LdpswOffset
set_option autoImplicit false
namespace IsaWitness.Chip.GB10
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Exception IsaWitness.Std.UserView.Decode
set_option autoImplicit false
theorem gb10_ldpswOffset_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : let cut := ldpswEntryState x s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ base before, SimdMemoryAddress x.Rn (pairBaseState cut) base before →
        SignedPairReleaseBacking (base + offset x) (pairLoadAccess (tc x) cut) before) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  Decode.ldpswOffset_branch_btt gb10GprPairBranchScope x s ready step encoding matched backing

end IsaWitness.Chip.GB10

end
