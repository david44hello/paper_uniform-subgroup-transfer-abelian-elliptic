# Cryptographic Timestamp Proof — paper_uniform-subgroup-transfer-abelian-elliptic (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_uniform-subgroup-transfer-abelian-elliptic (v3)`
- **Proof Package Generated:** `2026-12-23 09:31:49 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `0ad682fcad560ef14999bdb3ba985ee16ce743602026acaa9f29f4bbb136843d`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 09:31:47 UTC** (signed by DigiCert, serial `0x9E9528A5BD6F708FB09D14365676170F`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 09:31 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `uniform_subgroup_transfer_abelian_elliptic_v3_frozen.pdf` | 772,319 | `152f298626e60da0e76b7216d6c9c8eca78e1adb48128fb0e3a88a2e1fa87cbf` |
| `uniform_subgroup_transfer_abelian_elliptic_v3.tex` | 143,003 | `2cd0bcbb9416b14cb0d0d7f4d26a17e7cb7b93b8d05c0cb242a4e784053b14f0` |
| `uniform_subgroup_transfer_abelian_elliptic_v3_source.zip` | 44,515 | `d3d58e4b4d714315e2653c5911362de88f336910a4207d3201c6d83144cc2e01` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `0ad682fcad560ef14999bdb3ba985ee16ce743602026acaa9f29f4bbb136843d`) at **`2026-12-23 09:31:47 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `uniform_subgroup_transfer_abelian_elliptic_v3_frozen.pdf.tsr` certifies `uniform_subgroup_transfer_abelian_elliptic_v3_frozen.pdf` (SHA-256 `152f298626e60da0e76b7216d6c9c8eca78e1adb48128fb0e3a88a2e1fa87cbf`) at **`2026-12-23 09:31:47 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `0ad682fcad560ef14999bdb3ba985ee16ce743602026acaa9f29f4bbb136843d`) — **Pending Bitcoin confirmation — submitted 2026-12-23 09:31 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `uniform_subgroup_transfer_abelian_elliptic_v3_frozen.pdf.ots` certifies `uniform_subgroup_transfer_abelian_elliptic_v3_frozen.pdf` (SHA-256 `152f298626e60da0e76b7216d6c9c8eca78e1adb48128fb0e3a88a2e1fa87cbf`) — **Pending Bitcoin confirmation — submitted 2026-12-23 09:31 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25454589
- **GitHub:** https://github.com/david44hello/paper_uniform-subgroup-transfer-abelian-elliptic/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25454589`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_uniform-subgroup-transfer-abelian-elliptic/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_uniform-subgroup-transfer-abelian-elliptic`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_uniform-subgroup-transfer-abelian-elliptic (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `uniform_subgroup_transfer_abelian_elliptic_v3_frozen.pdf` and `uniform_subgroup_transfer_abelian_elliptic_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
