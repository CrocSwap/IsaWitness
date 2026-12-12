/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Page1
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Page129
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Page257
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Page385
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Page513
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Page641
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Page769
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Page897
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Page1025
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Page1153
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Page1281
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Page1409
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Page1537
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Page1665
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Page1793
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Page1921
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Page2049
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Page2177
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Page2305
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Page2433
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Page2561
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Page2689

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace Bridge

/-- Source identity at an actual SEE rank for this pinned model.
Every rank outside the manifest returns none. -/
def nameAt (r : Int) : Option (Key model) :=
  if r < 1409 then
    if r < 641 then
      if r < 257 then
        if r < 129 then
          SourceNames.page1 r
        else
          SourceNames.page129 r
      else
        if r < 385 then
          SourceNames.page257 r
        else
          if r < 513 then
            SourceNames.page385 r
          else
            SourceNames.page513 r
    else
      if r < 1025 then
        if r < 769 then
          SourceNames.page641 r
        else
          if r < 897 then
            SourceNames.page769 r
          else
            SourceNames.page897 r
      else
        if r < 1153 then
          SourceNames.page1025 r
        else
          if r < 1281 then
            SourceNames.page1153 r
          else
            SourceNames.page1281 r
  else
    if r < 2049 then
      if r < 1665 then
        if r < 1537 then
          SourceNames.page1409 r
        else
          SourceNames.page1537 r
      else
        if r < 1793 then
          SourceNames.page1665 r
        else
          if r < 1921 then
            SourceNames.page1793 r
          else
            SourceNames.page1921 r
    else
      if r < 2433 then
        if r < 2177 then
          SourceNames.page2049 r
        else
          if r < 2305 then
            SourceNames.page2177 r
          else
            SourceNames.page2305 r
      else
        if r < 2561 then
          SourceNames.page2433 r
        else
          if r < 2689 then
            SourceNames.page2561 r
          else
            SourceNames.page2689 r

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
