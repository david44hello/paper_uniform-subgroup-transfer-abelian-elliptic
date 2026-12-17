# Lean 4 Formalization (`UniformSubgroupTransfer`)

Lean toolchain: `leanprover/lean4:v4.35.0` (Mathlib `v4.35.0`), Apache License 2.0.

## Contents
- `UniformSubgroupTransfer/Defs/Core.lean` — Core definitions: `AmbientSpec`, `AmbientPoint`, `AmbGroupElem`, `IndepBlockElem`, `AdPoly`, `vanishingSpace`, `QuotientPoly`, `hilbertQ`, `SurjSubgroup`, `psiShear`, `psiShearPoly`, `legendreU0`/`legendreU1`, `polySize`, `signedBinarySteps`, `IsConstructible`, `IsZariskiGeneric`, `UpstreamOpenAI0a7d702_Exponents`, `HilbertSamuelBase`, `SheetGapData`, `SheetInclusionGapPackage`.
- `UniformSubgroupTransfer/Paper/Statements.lean` — All 23 public theorems mapped to the paper (`CLAIM_MAP.tsv`).
- `UniformSubgroupTransfer/Proofs/` — Six modular proof files (`AmbientGroup.lean`, `UVEAndMonodromy.lean`, `BinaryDoubling.lean`, `LeviShear.lean`, `UniformContact.lean`, `TransferEngine.lean`).
- `comparator/Challenge.lean` — Frozen statement challenge file for Comparator verification.
- `PrintAxioms.lean` — Public `#check` / `#print axioms` probe for all 23 public theorems.
- `scripts/check.sh` — Reproducible hash-lock, static hygiene, build, and `#print axioms` check.

## Build & Check
```bash
./scripts/check.sh
```
See `WHAT_TO_READ.md` for a guided tour and `AUDIT_NOTES.md` for full provenance and scope boundaries.
