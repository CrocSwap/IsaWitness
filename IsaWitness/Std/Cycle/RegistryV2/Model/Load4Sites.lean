/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1506

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def load4Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 29 10)) == (0x66002#20 : (BitVec 20)))) : Bool) : Bool), 576, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let size := (BitVec.slice __opcode 30 2)
        (decode_stlr_aarch64_instrs_memory_ordered_writeback Rt Rn size)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0000100010011111111111#22 : (BitVec 22))) : Bool) : Bool), 577, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rt2 := (BitVec.slice __opcode 10 5)
        let o0 := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 16 5)
        let L := (BitVec.slice __opcode 22 1)
        let size := (BitVec.slice __opcode 30 2)
        if ((((((((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access __opcode 10)])) != 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                   __opcode 11)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                 __opcode 12)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                               __opcode 13)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                             __opcode 14)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                           __opcode 16)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode 17)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode 18)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode 19)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode 20)])) != 1#1)) : Bool)
        then sailThrow ((Error_ConstrainedUnpredictable ()))
        else
          (do
            (decode_stlrb_aarch64_instrs_memory_ordered Rt Rn Rt2 o0 Rs L size))
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0100100010011111111111#22 : (BitVec 22))) : Bool) : Bool), 578, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rt2 := (BitVec.slice __opcode 10 5)
        let o0 := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 16 5)
        let L := (BitVec.slice __opcode 22 1)
        let size := (BitVec.slice __opcode 30 2)
        if ((((((((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access __opcode 10)])) != 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                   __opcode 11)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                 __opcode 12)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                               __opcode 13)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                             __opcode 14)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                           __opcode 16)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode 17)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode 18)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode 19)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode 20)])) != 1#1)) : Bool)
        then sailThrow ((Error_ConstrainedUnpredictable ()))
        else
          (do
            (decode_stlrh_aarch64_instrs_memory_ordered Rt Rn Rt2 o0 Rs L size))
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 15) (Sail.BitVec.extractLsb __opcode 29 15)) == (0b001000011111111#15 : (BitVec 15)))) : Bool) : Bool), 579, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rt2 := (BitVec.slice __opcode 10 5)
        let o0 := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 16 5)
        let L := (BitVec.slice __opcode 22 1)
        let sz := (BitVec.slice __opcode 30 1)
        if (((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access __opcode 16)])) != 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode 17)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode 18)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode 19)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode 20)])) != 1#1)) : Bool)
        then sailThrow ((Error_ConstrainedUnpredictable ()))
        else
          (do
            (decode_ldaxp_aarch64_instrs_memory_exclusive_pair Rt Rn Rt2 o0 Rs L sz))
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 15) (Sail.BitVec.extractLsb __opcode 29 15)) == (0b001000011111110#15 : (BitVec 15)))) : Bool) : Bool), 580, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rt2 := (BitVec.slice __opcode 10 5)
        let o0 := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 16 5)
        let L := (BitVec.slice __opcode 22 1)
        let sz := (BitVec.slice __opcode 30 1)
        if (((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access __opcode 16)])) != 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode 17)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode 18)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode 19)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode 20)])) != 1#1)) : Bool)
        then sailThrow ((Error_ConstrainedUnpredictable ()))
        else
          (do
            (decode_ldxp_aarch64_instrs_memory_exclusive_pair Rt Rn Rt2 o0 Rs L sz))
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001000001#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 581, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rt2 := (BitVec.slice __opcode 10 5)
        let o0 := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 16 5)
        let L := (BitVec.slice __opcode 22 1)
        let sz := (BitVec.slice __opcode 30 1)
        (decode_stlxp_aarch64_instrs_memory_exclusive_pair Rt Rn Rt2 o0 Rs L sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001000001#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 15 15)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 582, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rt2 := (BitVec.slice __opcode 10 5)
        let o0 := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 16 5)
        let L := (BitVec.slice __opcode 22 1)
        let sz := (BitVec.slice __opcode 30 1)
        (decode_stxp_aarch64_instrs_memory_exclusive_pair Rt Rn Rt2 o0 Rs L sz)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 29 10)) == (0x217FF#20 : (BitVec 20)))) : Bool) : Bool), 583, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rt2 := (BitVec.slice __opcode 10 5)
        let o0 := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 16 5)
        let L := (BitVec.slice __opcode 22 1)
        let size := (BitVec.slice __opcode 30 2)
        if ((((((((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                   __opcode 10)])) != 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                   __opcode 11)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                 __opcode 12)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                               __opcode 13)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                             __opcode 14)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                           __opcode 16)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode 17)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode 18)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode 19)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode 20)])) != 1#1)) : Bool)
        then sailThrow ((Error_ConstrainedUnpredictable ()))
        else
          (do
            (decode_ldaxr_aarch64_instrs_memory_exclusive_single Rt Rn Rt2
              o0 Rs L size))
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0000100001011111111111#22 : (BitVec 22))) : Bool) : Bool), 584, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rt2 := (BitVec.slice __opcode 10 5)
        let o0 := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 16 5)
        let L := (BitVec.slice __opcode 22 1)
        let size := (BitVec.slice __opcode 30 2)
        if ((((((((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                   __opcode 10)])) != 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                   __opcode 11)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                 __opcode 12)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                               __opcode 13)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                             __opcode 14)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                           __opcode 16)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode 17)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode 18)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode 19)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode 20)])) != 1#1)) : Bool)
        then sailThrow ((Error_ConstrainedUnpredictable ()))
        else
          (do
            (decode_ldaxrb_aarch64_instrs_memory_exclusive_single Rt
              Rn Rt2 o0 Rs L size))
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0100100001011111111111#22 : (BitVec 22))) : Bool) : Bool), 585, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rt2 := (BitVec.slice __opcode 10 5)
        let o0 := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 16 5)
        let L := (BitVec.slice __opcode 22 1)
        let size := (BitVec.slice __opcode 30 2)
        if ((((((((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                   __opcode 10)])) != 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                   __opcode 11)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                 __opcode 12)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                               __opcode 13)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                             __opcode 14)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                           __opcode 16)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode 17)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode 18)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode 19)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode 20)])) != 1#1)) : Bool)
        then sailThrow ((Error_ConstrainedUnpredictable ()))
        else
          (do
            (decode_ldaxrh_aarch64_instrs_memory_exclusive_single
              Rt Rn Rt2 o0 Rs L size))
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 20) (Sail.BitVec.extractLsb __opcode 29 10)) == (0x217DF#20 : (BitVec 20)))) : Bool) : Bool), 586, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rt2 := (BitVec.slice __opcode 10 5)
        let o0 := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 16 5)
        let L := (BitVec.slice __opcode 22 1)
        let size := (BitVec.slice __opcode 30 2)
        if ((((((((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                   __opcode 10)])) != 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                   __opcode 11)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                 __opcode 12)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                               __opcode 13)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                             __opcode 14)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                           __opcode 16)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode 17)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode 18)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode 19)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode 20)])) != 1#1)) : Bool)
        then sailThrow ((Error_ConstrainedUnpredictable ()))
        else
          (do
            (decode_ldxr_aarch64_instrs_memory_exclusive_single
              Rt Rn Rt2 o0 Rs L size))
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0000100001011111011111#22 : (BitVec 22))) : Bool) : Bool), 587, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rt2 := (BitVec.slice __opcode 10 5)
        let o0 := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 16 5)
        let L := (BitVec.slice __opcode 22 1)
        let size := (BitVec.slice __opcode 30 2)
        if ((((((((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                   __opcode 10)])) != 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                   __opcode 11)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                 __opcode 12)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                               __opcode 13)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                             __opcode 14)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                           __opcode 16)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode 17)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode 18)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode 19)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode 20)])) != 1#1)) : Bool)
        then
          sailThrow ((Error_ConstrainedUnpredictable ()))
        else
          (do
            (decode_ldxrb_aarch64_instrs_memory_exclusive_single
              Rt Rn Rt2 o0 Rs L size))
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b0100100001011111011111#22 : (BitVec 22))) : Bool) : Bool), 588, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rt2 := (BitVec.slice __opcode 10 5)
        let o0 := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 16 5)
        let L := (BitVec.slice __opcode 22 1)
        let size := (BitVec.slice __opcode 30 2)
        if ((((((((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                   __opcode 10)])) != 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                   __opcode 11)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                                 __opcode 12)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                               __opcode 13)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                             __opcode 14)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                           __opcode 16)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode 17)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode 18)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode 19)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode 20)])) != 1#1)) : Bool)
        then
          sailThrow ((Error_ConstrainedUnpredictable
            ()))
        else
          (do
            (decode_ldxrh_aarch64_instrs_memory_exclusive_single
              Rt Rn Rt2 o0 Rs L size))
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001000000#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111111#6 : (BitVec 6))))) : Bool) : Bool), 589, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rt2 := (BitVec.slice __opcode 10 5)
        let o0 := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 16 5)
        let L := (BitVec.slice __opcode 22 1)
        let size := (BitVec.slice __opcode 30 2)
        if (((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode 10)])) != 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode 11)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode 12)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode 13)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode 14)])) != 1#1)) : Bool)
        then
          sailThrow ((Error_ConstrainedUnpredictable
            ()))
        else
          (do
            (decode_stlxr_aarch64_instrs_memory_exclusive_single
              Rt Rn Rt2 o0 Rs L size))
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00001000000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111111#6 : (BitVec 6)))) : Bool) : Bool), 590, (do
        let Rt := (BitVec.slice __opcode 0 5)
        let Rn := (BitVec.slice __opcode 5 5)
        let Rt2 :=
          (BitVec.slice __opcode 10 5)
        let o0 := (BitVec.slice __opcode 15 1)
        let Rs := (BitVec.slice __opcode 16 5)
        let L := (BitVec.slice __opcode 22 1)
        let size :=
          (BitVec.slice __opcode 30 2)
        if (((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode 10)])) != 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode 11)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode 12)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode 13)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode 14)])) != 1#1)) : Bool)
        then
          sailThrow ((Error_ConstrainedUnpredictable
            ()))
        else
          (do
            (decode_stlxrb_aarch64_instrs_memory_exclusive_single
              Rt Rn Rt2 o0 Rs L size))
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01001000000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b111111#6 : (BitVec 6)))) : Bool) : Bool), 591, (do
        let Rt :=
          (BitVec.slice __opcode 0 5)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let Rt2 :=
          (BitVec.slice __opcode 10 5)
        let o0 :=
          (BitVec.slice __opcode 15 1)
        let Rs :=
          (BitVec.slice __opcode 16 5)
        let L :=
          (BitVec.slice __opcode 22 1)
        let size :=
          (BitVec.slice __opcode 30 2)
        if (((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode 10)])) != 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode 11)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode 12)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode 13)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode 14)])) != 1#1)) : Bool)
        then
          sailThrow ((Error_ConstrainedUnpredictable
            ()))
        else
          (do
            (decode_stlxrh_aarch64_instrs_memory_exclusive_single
              Rt Rn Rt2 o0 Rs L size))
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b001000000#9 : (BitVec 9))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011111#6 : (BitVec 6))))) : Bool) : Bool), 592, (do
        let Rt :=
          (BitVec.slice __opcode 0 5)
        let Rn :=
          (BitVec.slice __opcode 5 5)
        let Rt2 :=
          (BitVec.slice __opcode 10 5)
        let o0 :=
          (BitVec.slice __opcode 15 1)
        let Rs :=
          (BitVec.slice __opcode 16 5)
        let L :=
          (BitVec.slice __opcode 22 1)
        let size :=
          (BitVec.slice __opcode 30 2)
        if (((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode 10)])) != 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode 11)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode 12)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode 13)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode 14)])) != 1#1)) : Bool)
        then
          sailThrow ((Error_ConstrainedUnpredictable
            ()))
        else
          (do
            (decode_stxr_aarch64_instrs_memory_exclusive_single
              Rt Rn Rt2 o0 Rs L size))
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b00001000000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011111#6 : (BitVec 6)))) : Bool) : Bool), 593, (do
        let Rt :=
          (BitVec.slice __opcode 0
            5)
        let Rn :=
          (BitVec.slice __opcode 5
            5)
        let Rt2 :=
          (BitVec.slice __opcode
            10 5)
        let o0 :=
          (BitVec.slice __opcode
            15 1)
        let Rs :=
          (BitVec.slice __opcode
            16 5)
        let L :=
          (BitVec.slice __opcode
            22 1)
        let size :=
          (BitVec.slice __opcode
            30 2)
        if (((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode
                         10)])) != 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode
                         11)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode 12)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode 13)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode 14)])) != 1#1)) : Bool)
        then
          sailThrow ((Error_ConstrainedUnpredictable
            ()))
        else
          (do
            (decode_stxrb_aarch64_instrs_memory_exclusive_single
              Rt Rn Rt2 o0 Rs L
              size))
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b01001000000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b011111#6 : (BitVec 6)))) : Bool) : Bool), 594, (do
        let Rt :=
          (BitVec.slice
            __opcode 0 5)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let Rt2 :=
          (BitVec.slice
            __opcode 10 5)
        let o0 :=
          (BitVec.slice
            __opcode 15 1)
        let Rs :=
          (BitVec.slice
            __opcode 16 5)
        let L :=
          (BitVec.slice
            __opcode 22 1)
        let size :=
          (BitVec.slice
            __opcode 30 2)
        if (((((((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode
                         10)])) != 1#1) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                         __opcode
                         11)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                       __opcode
                       12)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                     __opcode
                     13)])) != 1#1)) || ((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access
                   __opcode 14)])) != 1#1)) : Bool)
        then
          sailThrow ((Error_ConstrainedUnpredictable
            ()))
        else
          (do
            (decode_stxrh_aarch64_instrs_memory_exclusive_single
              Rt Rn Rt2 o0 Rs
              L size))
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0x19#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b000100#6 : (BitVec 6))))) : Bool) : Bool), 595, (do
        let Rt :=
          (BitVec.slice
            __opcode 0 5)
        let Rn :=
          (BitVec.slice
            __opcode 5 5)
        let opc :=
          (BitVec.slice
            __opcode 12 3)
        let o3 :=
          (BitVec.slice
            __opcode 15 1)
        let Rt2 :=
          (BitVec.slice
            __opcode 16 5)
        let R :=
          (BitVec.slice
            __opcode 22 1)
        let A :=
          (BitVec.slice
            __opcode 23 1)
        let S :=
          (BitVec.slice
            __opcode 30 1)
        (decode_ldclrp_aarch64_instrs_memory_atomicops_ld_128_ldclrp
          Rt Rn opc o3 Rt2
          R A S)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 31 21)) == (0b11011001011#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b00#2 : (BitVec 2)))) : Bool) : Bool), 596, (do
        let Xt :=
          (BitVec.slice
            __opcode 0
            5)
        let Xn :=
          (BitVec.slice
            __opcode 5
            5)
        let imm9 :=
          (BitVec.slice
            __opcode
            12 9)
        (decode_ldg_aarch64_instrs_integer_tags_mcgettag
          Xt Xn imm9)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 22) (Sail.BitVec.extractLsb __opcode 31 10)) == (0b1101100111100000000000#22 : (BitVec 22))) : Bool) : Bool), 597, (do
        let Xt :=
          (BitVec.slice
            __opcode
            0 5)
        let Xn :=
          (BitVec.slice
            __opcode
            5 5)
        (decode_ldgm_aarch64_instrs_integer_tags_mcgettagarray
          Xt Xn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 31 31)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 29 21)) == (0b011001010#9 : (BitVec 9))) && (((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb __opcode 15 13)) == (0b000#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 11 10)) == (0b10#2 : (BitVec 2)))))) : Bool) : Bool), 598, (do
        let Rt :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let opc2 :=
          (BitVec.slice
            __opcode
            12
            4)
        let Rt2 :=
          (BitVec.slice
            __opcode
            16
            5)
        let L :=
          (BitVec.slice
            __opcode
            22
            1)
        let size :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_ldiapp_aarch64_instrs_memory_ordered_pair_ldiapp
          Rt
          Rn
          opc2
          Rt2
          L
          size)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 30 22)) == (0b010100001#9 : (BitVec 9))) : Bool) : Bool), 599, (do
        let Rt :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Rt2 :=
          (BitVec.slice
            __opcode
            10
            5)
        let imm7 :=
          (BitVec.slice
            __opcode
            15
            7)
        let L :=
          (BitVec.slice
            __opcode
            22
            1)
        let opc :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_ldnp_gen_aarch64_instrs_memory_pair_general_no_alloc
          Rt
          Rn
          Rt2
          imm7
          L
          opc)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 9) (Sail.BitVec.extractLsb __opcode 30 22)) == (0b010100000#9 : (BitVec 9))) : Bool) : Bool), 600, (do
        let Rt :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Rt2 :=
          (BitVec.slice
            __opcode
            10
            5)
        let imm7 :=
          (BitVec.slice
            __opcode
            15
            7)
        let L :=
          (BitVec.slice
            __opcode
            22
            1)
        let opc :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_stnp_gen_aarch64_instrs_memory_pair_general_no_alloc
          Rt
          Rn
          Rt2
          imm7
          L
          opc)
        (pure false))⟩,
    ⟨((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 29 22)) == (0xB1#8 : (BitVec 8))) : Bool) : Bool), 601, (do
        let Rt :=
          (BitVec.slice
            __opcode
            0
            5)
        let Rn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Rt2 :=
          (BitVec.slice
            __opcode
            10
            5)
        let imm7 :=
          (BitVec.slice
            __opcode
            15
            7)
        let L :=
          (BitVec.slice
            __opcode
            22
            1)
        let opc :=
          (BitVec.slice
            __opcode
            30
            2)
        (decode_ldnp_fpsimd_aarch64_instrs_memory_pair_simdfp_no_alloc
          Rt
          Rn
          Rt2
          imm7
          L
          opc)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
