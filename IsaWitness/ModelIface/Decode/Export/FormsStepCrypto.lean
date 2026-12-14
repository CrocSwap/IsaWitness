/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.CryptoSha3
public import IsaWitness.ModelIface.Decode.FormsStep.CryptoAes
public import IsaWitness.ModelIface.Decode.FormsStep.CryptoPmull
public import IsaWitness.ModelIface.Decode.FormsStep.CryptoSha1
public import IsaWitness.ModelIface.Decode.FormsStep.CryptoSha256
public import IsaWitness.ModelIface.Decode.FormsStep.CryptoSha512
public import IsaWitness.ModelIface.Decode.FormsStep.CryptoSm3Part
public import IsaWitness.ModelIface.Decode.FormsStep.CryptoSm3Rounds
public import IsaWitness.ModelIface.Decode.FormsStep.CryptoSm4

/-!
# `IsaWitness.ModelIface.Decode.Export.FormsStepCrypto` (D1005 / D1006)

Exports `FormsStep` step equations for all 32 Crypto forms (`surge-program-a`):
- `CryptoSha3` (4/4): `BCAX`, `EOR3`, `RAX1`, `XAR`.
- `CryptoAes` (4/4): `AESD`, `AESE`, `AESIMC`, `AESMC`.
- `CryptoPmull` (1/1): `PMULL`.
- `CryptoSha1` (6/6): `SHA1C`, `SHA1H`, `SHA1M`, `SHA1P`, `SHA1SU0`, `SHA1SU1`.
- `CryptoSha256` (4/4): `SHA256H`, `SHA256H2`, `SHA256SU0`, `SHA256SU1`.
- `CryptoSha512` (4/4): `SHA512H`, `SHA512H2`, `SHA512SU0`, `SHA512SU1`.
- `CryptoSm3Part
- `CryptoSm3Part` / `CryptoSm3Rounds` (7/7): `SM3PARTW1`, `SM3PARTW2`, `SM3SS1`,
  `SM3TT1A`, `SM3TT1B`, `SM3TT2A`, `SM3TT2B`.
- `CryptoSm4` (2/2): `SM4E`, `SM4EKEY`.
-/
