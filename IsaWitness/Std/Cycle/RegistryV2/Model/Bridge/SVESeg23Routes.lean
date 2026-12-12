/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

def sVESeg23Routes : List Route :=
  [ ⟨(.both (.slice 20 12 0xA5C#12) (.slice 13 3 0b101#3)), 1974⟩,
    ⟨(.both (.slice 20 12 0xA5E#12) (.slice 13 3 0b101#3)), 1975⟩,
    ⟨(.both (.slice 20 12 0xA41#12) (.slice 13 3 0b101#3)), 1976⟩,
    ⟨(.both (.slice 20 12 0xA43#12) (.slice 13 3 0b101#3)), 1977⟩,
    ⟨(.both (.slice 20 12 0xA45#12) (.slice 13 3 0b101#3)), 1978⟩,
    ⟨(.both (.slice 20 12 0xA47#12) (.slice 13 3 0b101#3)), 1979⟩,
    ⟨(.both (.slice 20 12 0xA49#12) (.slice 13 3 0b101#3)), 1980⟩,
    ⟨(.both (.slice 20 12 0xA4B#12) (.slice 13 3 0b101#3)), 1981⟩,
    ⟨(.both (.slice 20 12 0xA4D#12) (.slice 13 3 0b101#3)), 1982⟩,
    ⟨(.both (.slice 20 12 0xA4F#12) (.slice 13 3 0b101#3)), 1983⟩,
    ⟨(.both (.slice 20 12 0xA51#12) (.slice 13 3 0b101#3)), 1984⟩,
    ⟨(.both (.slice 20 12 0xA53#12) (.slice 13 3 0b101#3)), 1985⟩,
    ⟨(.both (.slice 20 12 0xA55#12) (.slice 13 3 0b101#3)), 1986⟩,
    ⟨(.both (.slice 20 12 0xA57#12) (.slice 13 3 0b101#3)), 1987⟩,
    ⟨(.both (.slice 20 12 0xA59#12) (.slice 13 3 0b101#3)), 1988⟩,
    ⟨(.both (.slice 20 12 0xA5B#12) (.slice 13 3 0b101#3)), 1989⟩,
    ⟨(.both (.slice 20 12 0xA5D#12) (.slice 13 3 0b101#3)), 1990⟩,
    ⟨(.both (.slice 20 12 0xA5F#12) (.slice 13 3 0b101#3)), 1991⟩,
    ⟨(.both (.slice 20 12 0xA51#12) (.slice 13 3 0b001#3)), 1992⟩,
    ⟨(.both (.slice 20 12 0xA59#12) (.slice 13 3 0b001#3)), 1993⟩,
    ⟨(.both (.slice 20 12 0xA40#12) (.slice 13 3 0b111#3)), 1994⟩,
    ⟨(.both (.slice 20 12 0xA48#12) (.slice 13 3 0b111#3)), 1995⟩,
    ⟨(.both (.slice 20 12 0xA50#12) (.slice 13 3 0b111#3)), 1996⟩,
    ⟨(.both (.slice 20 12 0xA58#12) (.slice 13 3 0b111#3)), 1997⟩,
    ⟨(.both (.slice 20 12 0xA42#12) (.slice 13 3 0b111#3)), 1998⟩,
    ⟨(.both (.slice 20 12 0xA4A#12) (.slice 13 3 0b111#3)), 1999⟩,
    ⟨(.both (.slice 20 12 0xA52#12) (.slice 13 3 0b111#3)), 2000⟩,
    ⟨(.both (.slice 20 12 0xA5A#12) (.slice 13 3 0b111#3)), 2001⟩,
    ⟨(.both (.slice 20 12 0xA44#12) (.slice 13 3 0b111#3)), 2002⟩,
    ⟨(.both (.slice 20 12 0xA4C#12) (.slice 13 3 0b111#3)), 2003⟩,
    ⟨(.both (.slice 20 12 0xA54#12) (.slice 13 3 0b111#3)), 2004⟩,
    ⟨(.both (.slice 20 12 0xA5C#12) (.slice 13 3 0b111#3)), 2005⟩,
    ⟨(.both (.slice 20 12 0xA46#12) (.slice 13 3 0b111#3)), 2006⟩,
    ⟨(.both (.slice 20 12 0xA4E#12) (.slice 13 3 0b111#3)), 2007⟩,
    ⟨(.both (.slice 20 12 0xA56#12) (.slice 13 3 0b111#3)), 2008⟩,
    ⟨(.both (.slice 20 12 0xA5E#12) (.slice 13 3 0b111#3)), 2009⟩,
    ⟨(.both (.slice 20 12 0xA49#12) (.slice 13 3 0b111#3)), 2010⟩,
    ⟨(.both (.slice 20 12 0xA51#12) (.slice 13 3 0b111#3)), 2011⟩,
    ⟨(.both (.slice 20 12 0xA59#12) (.slice 13 3 0b111#3)), 2012⟩,
    ⟨(.both (.slice 20 12 0xA40#12) (.slice 13 3 0b001#3)), 2013⟩,
    ⟨(.both (.slice 20 12 0xA48#12) (.slice 13 3 0b001#3)), 2014⟩,
    ⟨(.both (.slice 20 12 0xA50#12) (.slice 13 3 0b001#3)), 2015⟩,
    ⟨(.both (.slice 20 12 0xA58#12) (.slice 13 3 0b001#3)), 2016⟩,
    ⟨(.both (.slice 20 12 0xA42#12) (.slice 13 3 0b001#3)), 2017⟩,
    ⟨(.both (.slice 20 12 0xA4A#12) (.slice 13 3 0b001#3)), 2018⟩ ]

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
