/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Site
public import ArmFull.Fn.M1048

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.exception

def sMESeg13Sites (__opcode : BitVec 32) : List (Site Bool) := [
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 15 5)) == (0b10101000000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b01#2 : (BitVec 2)))))) : Bool) : Bool), 2650, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 4)
        let Zdn := (BitVec.slice __opcode 2 3)
        let U := (BitVec.slice __opcode 0 1)
        (decode_UMAX_MZ_ZZV_4x1 size Zm Zdn U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 15 5)) == (0b10101000000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2)))))) : Bool) : Bool), 2651, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 4)
        let Zdn := (BitVec.slice __opcode 2 3)
        let U := (BitVec.slice __opcode 0 1)
        (decode_SMAX_MZ_ZZV_4x1 size Zm Zdn U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 16 5)) == (0x581#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 2652, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 17 4)
        let Zdn := (BitVec.slice __opcode 1 4)
        let U := (BitVec.slice __opcode 0 1)
        (decode_UMIN_MZ_ZZW_2x2 size Zm Zdn U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 16 5)) == (0x581#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 2653, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 17 4)
        let Zdn := (BitVec.slice __opcode 1 4)
        let U := (BitVec.slice __opcode 0 1)
        (decode_SMIN_MZ_ZZW_2x2 size Zm Zdn U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 15 5)) == (0b10100000001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 2654, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 4)
        let Zdn := (BitVec.slice __opcode 1 4)
        let U := (BitVec.slice __opcode 0 1)
        (decode_UMIN_MZ_ZZV_2x1 size Zm Zdn U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 15 5)) == (0b10100000001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 2655, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 4)
        let Zdn := (BitVec.slice __opcode 1 4)
        let U := (BitVec.slice __opcode 0 1)
        (decode_SMIN_MZ_ZZV_2x1 size Zm Zdn U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 17 5)) == (0b0010111000001#13 : (BitVec 13))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b01#2 : (BitVec 2)))))) : Bool) : Bool), 2656, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 18 3)
        let Zdn := (BitVec.slice __opcode 2 3)
        let U := (BitVec.slice __opcode 0 1)
        (decode_UMIN_MZ_ZZW_4x4 size Zm Zdn U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 17 5)) == (0b0010111000001#13 : (BitVec 13))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2)))))) : Bool) : Bool), 2657, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 18 3)
        let Zdn := (BitVec.slice __opcode 2 3)
        let U := (BitVec.slice __opcode 0 1)
        (decode_SMIN_MZ_ZZW_4x4 size Zm Zdn U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 15 5)) == (0b10101000001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b01#2 : (BitVec 2)))))) : Bool) : Bool), 2658, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 4)
        let Zdn := (BitVec.slice __opcode 2 3)
        let U := (BitVec.slice __opcode 0 1)
        (decode_UMIN_MZ_ZZV_4x1 size Zm Zdn U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 15 5)) == (0b10101000001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2)))))) : Bool) : Bool), 2659, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 4)
        let Zdn := (BitVec.slice __opcode 2 3)
        let U := (BitVec.slice __opcode 0 1)
        (decode_SMIN_MZ_ZZV_4x1 size Zm Zdn U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 16 5)) == (0x591#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 2660, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 17 4)
        let Zdn := (BitVec.slice __opcode 1 4)
        let U := (BitVec.slice __opcode 0 1)
        (decode_URSHL_MZ_ZZW_2x2 size Zm Zdn U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 16 5)) == (0x591#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 2661, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 17 4)
        let Zdn := (BitVec.slice __opcode 1 4)
        let U := (BitVec.slice __opcode 0 1)
        (decode_SRSHL_MZ_ZZW_2x2 size Zm Zdn U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 15 5)) == (0b10100010001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 2662, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 4)
        let Zdn := (BitVec.slice __opcode 1 4)
        let U := (BitVec.slice __opcode 0 1)
        (decode_URSHL_MZ_ZZV_2x1 size Zm Zdn U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 15 5)) == (0b10100010001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 2663, (do
        let size := (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 16 4)
        let Zdn := (BitVec.slice __opcode 1 4)
        let U := (BitVec.slice __opcode 0 1)
        (decode_SRSHL_MZ_ZZV_2x1 size Zm Zdn U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 17 5)) == (0b0010111010001#13 : (BitVec 13))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b01#2 : (BitVec 2)))))) : Bool) : Bool), 2664, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Zm := (BitVec.slice __opcode 18 3)
        let Zdn := (BitVec.slice __opcode 2 3)
        let U := (BitVec.slice __opcode 0 1)
        (decode_URSHL_MZ_ZZW_4x4 size Zm Zdn U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 17 5)) == (0b0010111010001#13 : (BitVec 13))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2)))))) : Bool) : Bool), 2665, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Zm :=
          (BitVec.slice __opcode 18 3)
        let Zdn :=
          (BitVec.slice __opcode 2 3)
        let U :=
          (BitVec.slice __opcode 0 1)
        (decode_SRSHL_MZ_ZZW_4x4 size Zm
          Zdn U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 15 5)) == (0b10101010001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b01#2 : (BitVec 2)))))) : Bool) : Bool), 2666, (do
        let size :=
          (BitVec.slice __opcode 22 2)
        let Zm :=
          (BitVec.slice __opcode 16 4)
        let Zdn :=
          (BitVec.slice __opcode 2 3)
        let U :=
          (BitVec.slice __opcode 0 1)
        (decode_URSHL_MZ_ZZV_4x1 size
          Zm Zdn U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 15 5)) == (0b10101010001#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2)))))) : Bool) : Bool), 2667, (do
        let size :=
          (BitVec.slice __opcode
            22 2)
        let Zm :=
          (BitVec.slice __opcode
            16 4)
        let Zdn :=
          (BitVec.slice __opcode 2
            3)
        let U :=
          (BitVec.slice __opcode 0
            1)
        (decode_SRSHL_MZ_ZZV_4x1
          size Zm Zdn U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 16 5)) == (0x5A0#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 2668, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let Zm :=
          (BitVec.slice
            __opcode 17 4)
        let Zdn :=
          (BitVec.slice
            __opcode 1 4)
        (decode_SQDMULH_MZ_ZZW_2x2
          size Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 15 5)) == (0b10100100000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 2669, (do
        let size :=
          (BitVec.slice
            __opcode 22 2)
        let Zm :=
          (BitVec.slice
            __opcode 16 4)
        let Zdn :=
          (BitVec.slice
            __opcode 1 4)
        (decode_SQDMULH_MZ_ZZV_2x1
          size Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 13) (Sail.BitVec.extractLsb __opcode 17 5)) == (0b0010111100000#13 : (BitVec 13))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2)))))) : Bool) : Bool), 2670, (do
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let Zm :=
          (BitVec.slice
            __opcode
            18 3)
        let Zdn :=
          (BitVec.slice
            __opcode 2
            3)
        (decode_SQDMULH_MZ_ZZW_4x4
          size Zm Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 15 5)) == (0b10101100000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2)))))) : Bool) : Bool), 2671, (do
        let size :=
          (BitVec.slice
            __opcode
            22 2)
        let Zm :=
          (BitVec.slice
            __opcode
            16 4)
        let Zdn :=
          (BitVec.slice
            __opcode
            2 3)
        (decode_SQDMULH_MZ_ZZV_4x1
          size Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 15 5)) == (0b10100011000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 2672, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            4)
        let Zdn :=
          (BitVec.slice
            __opcode
            1
            4)
        (decode_ADD_MZ_ZZV_2x1
          size
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 21 20)) == (0b10#2 : (BitVec 2))) && (((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb __opcode 15 5)) == (0b10101011000#11 : (BitVec 11))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2)))))) : Bool) : Bool), 2673, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            4)
        let Zdn :=
          (BitVec.slice
            __opcode
            2
            3)
        (decode_ADD_MZ_ZZV_4x1
          size
          Zm
          Zdn)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110001#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1)))))) : Bool) : Bool), 2674, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Zd :=
          (BitVec.slice
            __opcode
            1
            4)
        let U :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_UCLAMP_MZ_ZZ_2
          size
          Zm
          Zn
          Zd
          U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110001#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1)))))) : Bool) : Bool), 2675, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Zd :=
          (BitVec.slice
            __opcode
            1
            4)
        let U :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_SCLAMP_MZ_ZZ_2
          size
          Zm
          Zn
          Zd
          U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110011#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b01#2 : (BitVec 2)))))) : Bool) : Bool), 2676, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Zd :=
          (BitVec.slice
            __opcode
            2
            3)
        let U :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_UCLAMP_MZ_ZZ_4
          size
          Zm
          Zn
          Zd
          U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110011#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2)))))) : Bool) : Bool), 2677, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Zm :=
          (BitVec.slice
            __opcode
            16
            5)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Zd :=
          (BitVec.slice
            __opcode
            2
            3)
        let U :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_SCLAMP_MZ_ZZ_4
          size
          Zm
          Zn
          Zd
          U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x978#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2678, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Zd :=
          (BitVec.slice
            __opcode
            1
            4)
        let U :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_UUNPK_MZ_Z_2
          size
          Zn
          Zd
          U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0x978#12 : (BitVec 12))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 0 0)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2679, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Zn :=
          (BitVec.slice
            __opcode
            5
            5)
        let Zd :=
          (BitVec.slice
            __opcode
            1
            4)
        let U :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_SUNPK_MZ_Z_2
          size
          Zn
          Zd
          U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0xD78#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 5 5)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b01#2 : (BitVec 2)))))) : Bool) : Bool), 2680, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Zn :=
          (BitVec.slice
            __opcode
            6
            4)
        let Zd :=
          (BitVec.slice
            __opcode
            2
            3)
        let U :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_UUNPK_MZ_Z_4
          size
          Zn
          Zd
          U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 21 10)) == (0xD78#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 5 5)) == (0#1 : (BitVec 1))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 1 0)) == (0b00#2 : (BitVec 2)))))) : Bool) : Bool), 2681, (do
        let size :=
          (BitVec.slice
            __opcode
            22
            2)
        let Zn :=
          (BitVec.slice
            __opcode
            6
            4)
        let Zd :=
          (BitVec.slice
            __opcode
            2
            3)
        let U :=
          (BitVec.slice
            __opcode
            0
            1)
        (decode_SUNPK_MZ_Z_4
          size
          Zn
          Zd
          U)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC1E#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110101#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 5 5)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2682, (do
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let Zn :=
          (BitVec.slice
            __opcode
            6
            4)
        let U :=
          (BitVec.slice
            __opcode
            5
            1)
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SQRSHR_Z_MZ2__
          imm4
          Zn
          U
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC1E#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110101#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 5 5)) == (1#1 : (BitVec 1))))) : Bool) : Bool), 2683, (do
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let Zn :=
          (BitVec.slice
            __opcode
            6
            4)
        let U :=
          (BitVec.slice
            __opcode
            5
            1)
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_UQRSHR_Z_MZ2__
          imm4
          Zn
          U
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 12) (Sail.BitVec.extractLsb __opcode 31 20)) == (0xC1F#12 : (BitVec 12))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110101#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 5 5)) == (0#1 : (BitVec 1))))) : Bool) : Bool), 2684, (do
        let imm4 :=
          (BitVec.slice
            __opcode
            16
            4)
        let Zn :=
          (BitVec.slice
            __opcode
            6
            4)
        let U :=
          (BitVec.slice
            __opcode
            5
            1)
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SQRSHRU_Z_MZ2__
          imm4
          Zn
          U
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110111#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 6 5)) == (0b00#2 : (BitVec 2)))))) : Bool) : Bool), 2685, (do
        let tsize :=
          (BitVec.slice
            __opcode
            22
            2)
        let imm5 :=
          (BitVec.slice
            __opcode
            16
            5)
        let N :=
          (BitVec.slice
            __opcode
            10
            1)
        let Zn :=
          (BitVec.slice
            __opcode
            7
            3)
        let U :=
          (BitVec.slice
            __opcode
            5
            1)
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SQRSHRN_Z_MZ4__
          tsize
          imm5
          N
          Zn
          U
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110111#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 6 5)) == (0b01#2 : (BitVec 2)))))) : Bool) : Bool), 2686, (do
        let tsize :=
          (BitVec.slice
            __opcode
            22
            2)
        let imm5 :=
          (BitVec.slice
            __opcode
            16
            5)
        let N :=
          (BitVec.slice
            __opcode
            10
            1)
        let Zn :=
          (BitVec.slice
            __opcode
            7
            3)
        let U :=
          (BitVec.slice
            __opcode
            5
            1)
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_UQRSHRN_Z_MZ4__
          tsize
          imm5
          N
          Zn
          U
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110111#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 6 5)) == (0b10#2 : (BitVec 2)))))) : Bool) : Bool), 2687, (do
        let tsize :=
          (BitVec.slice
            __opcode
            22
            2)
        let imm5 :=
          (BitVec.slice
            __opcode
            16
            5)
        let N :=
          (BitVec.slice
            __opcode
            10
            1)
        let Zn :=
          (BitVec.slice
            __opcode
            7
            3)
        let U :=
          (BitVec.slice
            __opcode
            5
            1)
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SQRSHRUN_Z_MZ4__
          tsize
          imm5
          N
          Zn
          U
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110110#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 6 5)) == (0b00#2 : (BitVec 2)))))) : Bool) : Bool), 2688, (do
        let tsize :=
          (BitVec.slice
            __opcode
            22
            2)
        let imm5 :=
          (BitVec.slice
            __opcode
            16
            5)
        let N :=
          (BitVec.slice
            __opcode
            10
            1)
        let Zn :=
          (BitVec.slice
            __opcode
            7
            3)
        let U :=
          (BitVec.slice
            __opcode
            5
            1)
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_SQRSHR_Z_MZ4__
          tsize
          imm5
          N
          Zn
          U
          Zd)
        (pure false))⟩,
    ⟨(((((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb __opcode 31 24)) == (0xC1#8 : (BitVec 8))) && (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb __opcode 21 21)) == (1#1 : (BitVec 1))) && (((Sail.BitVec.castWidth (m := 6) (Sail.BitVec.extractLsb __opcode 15 10)) == (0b110110#6 : (BitVec 6))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb __opcode 6 5)) == (0b01#2 : (BitVec 2)))))) : Bool) : Bool), 2689, (do
        let tsize :=
          (BitVec.slice
            __opcode
            22
            2)
        let imm5 :=
          (BitVec.slice
            __opcode
            16
            5)
        let N :=
          (BitVec.slice
            __opcode
            10
            1)
        let Zn :=
          (BitVec.slice
            __opcode
            7
            3)
        let U :=
          (BitVec.slice
            __opcode
            5
            1)
        let Zd :=
          (BitVec.slice
            __opcode
            0
            5)
        (decode_UQRSHR_Z_MZ4__
          tsize
          imm5
          N
          Zn
          U
          Zd)
        (pure false))⟩ ]

end
end IsaWitness.Std.Cycle.RegistryV2.Model
