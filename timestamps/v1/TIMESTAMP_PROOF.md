# Cryptographic Timestamp Proof — paper_3d-ising-completeness-all-energies (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_3d-ising-completeness-all-energies (v1)`
- **Proof Package Generated:** `2026-12-24 12:00:25 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `5a00d12f1ff2f72b515beb59cfc09982c04461fe5b4731141a67a23f457a076d`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 12:00:18 UTC** (signed by DigiCert, serial `0xE903E9E6EBDD31D8E99C5EBD896D7B84`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 12:00 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `3d_ising_completeness_all_energies_v1.pdf` | 889,352 | `d52b4dec42c9064c2393f52785e6854c7ee243a30cd5950212faebc86106d9ed` |
| `3d_ising_completeness_all_energies_v1.tex` | 267,289 | `5e1beb8389d5687b52ecbbdbe89e40e02c1610e19f1f25d22519143b36ff89e5` |
| `3d_ising_completeness_all_energies_v1_source.zip` | 81,692 | `26aaa9a2546c7240ce184ab32aa504343bc09a9c440db02f13d5168fd06ea3b9` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `5a00d12f1ff2f72b515beb59cfc09982c04461fe5b4731141a67a23f457a076d`) at **`2026-12-24 12:00:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `3d_ising_completeness_all_energies_v1.pdf.tsr` certifies `3d_ising_completeness_all_energies_v1.pdf` (SHA-256 `d52b4dec42c9064c2393f52785e6854c7ee243a30cd5950212faebc86106d9ed`) at **`2026-12-24 12:00:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `5a00d12f1ff2f72b515beb59cfc09982c04461fe5b4731141a67a23f457a076d`) — **Pending Bitcoin confirmation — submitted 2026-12-24 12:00 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `3d_ising_completeness_all_energies_v1.pdf.ots` certifies `3d_ising_completeness_all_energies_v1.pdf` (SHA-256 `d52b4dec42c9064c2393f52785e6854c7ee243a30cd5950212faebc86106d9ed`) — **Pending Bitcoin confirmation — submitted 2026-12-24 12:00 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25599032
- **GitHub:** https://github.com/david44hello/paper_3d-ising-completeness-all-energies/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25599032`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_3d-ising-completeness-all-energies/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_3d-ising-completeness-all-energies`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_3d-ising-completeness-all-energies (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `3d_ising_completeness_all_energies_v1.pdf` and `3d_ising_completeness_all_energies_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
