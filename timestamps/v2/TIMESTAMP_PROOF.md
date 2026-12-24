# Cryptographic Timestamp Proof — paper_3d-ising-completeness-all-energies (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_3d-ising-completeness-all-energies (v2)`
- **Proof Package Generated:** `2026-12-24 19:15:24 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `15e4997ea1616c0a89877ff2be6496223b7bc757a458a760940dd12837b6db83`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 19:15:22 UTC** (signed by DigiCert, serial `0x99346DA7266D3A68B80F9016756AFC5A`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 19:15 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `3d_ising_completeness_all_energies_v2.pdf` | 1,089,201 | `1211d36c496a29f79dc0932591e07b8efd23f3cafc433abc54331b9ce2dd0585` |
| `3d_ising_completeness_all_energies_v2.tex` | 386,942 | `52b523235180754ba29021acb880fe8e52e86166f0a702c7918f030b2d8e1316` |
| `3d_ising_completeness_all_energies_v2_source.zip` | 119,703 | `6b4c750e8c3ac922859ee1e84c6144fc6ae562b7df2a699728bc6572dcd1687c` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `15e4997ea1616c0a89877ff2be6496223b7bc757a458a760940dd12837b6db83`) at **`2026-12-24 19:15:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `3d_ising_completeness_all_energies_v2.pdf.tsr` certifies `3d_ising_completeness_all_energies_v2.pdf` (SHA-256 `1211d36c496a29f79dc0932591e07b8efd23f3cafc433abc54331b9ce2dd0585`) at **`2026-12-24 19:15:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `15e4997ea1616c0a89877ff2be6496223b7bc757a458a760940dd12837b6db83`) — **Pending Bitcoin confirmation — submitted 2026-12-24 19:15 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `3d_ising_completeness_all_energies_v2.pdf.ots` certifies `3d_ising_completeness_all_energies_v2.pdf` (SHA-256 `1211d36c496a29f79dc0932591e07b8efd23f3cafc433abc54331b9ce2dd0585`) — **Pending Bitcoin confirmation — submitted 2026-12-24 19:15 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25610864
- **GitHub:** https://github.com/david44hello/paper_3d-ising-completeness-all-energies/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25610864`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_3d-ising-completeness-all-energies/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_3d-ising-completeness-all-energies`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_3d-ising-completeness-all-energies (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `3d_ising_completeness_all_energies_v2.pdf` and `3d_ising_completeness_all_energies_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
