/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Descriptor

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

namespace Sve

/-- Git tree of model/ArmFull. The eight roots have identical geometry in
the 786 and 794 inventory extracts. Each has a single cube, no reserved
subcubes or lower SEE floor, and requires no floating-point laws. -/
def model : String := "bc9ef94fdf64eb659ba16ac8b5698a121f7bdb59"

def whileloKey : Key model := ⟨"__DecodeA64_SVE", "decode_WHILELO_P_P_RR__"⟩
def whilelo : Descriptor whileloKey := ⟨0xff20ec10#32, 0x25200c00#32, [], 1256, none, false⟩

def cntbKey : Key model := ⟨"__DecodeA64_SVE", "decode_CNTB_R_S__"⟩
def cntb : Descriptor cntbKey := ⟨0xfff0fc00#32, 0x0420e000#32, [], 1346, none, false⟩

def dupKey : Key model := ⟨"__DecodeA64_SVE", "decode_DUP_Z_R__"⟩
def dup : Descriptor dupKey := ⟨0xff3ffc00#32, 0x05203800#32, [], 1441, none, false⟩

def ptrueKey : Key model := ⟨"__DecodeA64_SVE", "decode_PTRUE_P_S__"⟩
def ptrue : Descriptor ptrueKey := ⟨0xff3ffc10#32, 0x2518e000#32, [], 1456, none, false⟩

def ld1bBrKey : Key model := ⟨"__DecodeA64_SVE", "decode_LD1B_Z_P_BR_U8"⟩
def ld1bBr : Descriptor ld1bBrKey := ⟨0xffe0e000#32, 0xa4004000#32, [], 1899, none, false⟩

def ld1bBiKey : Key model := ⟨"__DecodeA64_SVE", "decode_LD1B_Z_P_BI_U8"⟩
def ld1bBi : Descriptor ld1bBiKey := ⟨0xfff0e000#32, 0xa400a000#32, [], 1960, none, false⟩

def st1bBrKey : Key model := ⟨"__DecodeA64_SVE", "decode_ST1B_Z_P_BR__"⟩
def st1bBr : Descriptor st1bBrKey := ⟨0xff80e000#32, 0xe4004000#32, [], 2095, none, false⟩

def st1bBiKey : Key model := ⟨"__DecodeA64_SVE", "decode_ST1B_Z_P_BI__"⟩
def st1bBi : Descriptor st1bBiKey := ⟨0xff90e000#32, 0xe400e000#32, [], 2148, none, false⟩

end Sve

end
end IsaWitness.Std.RegistryV2
