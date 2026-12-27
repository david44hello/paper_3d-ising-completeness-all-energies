# Cryptographic Timestamp Proof — paper_3d-ising-completeness-all-energies (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_3d-ising-completeness-all-energies (v4)`
- **Proof Package Generated:** `2026-12-27 07:45:35 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `01b46cc80adb01d446156b94eea21b45cfc8fd2199bbdc4e27ff7782ecbea2a4`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-27 07:45:29 UTC** (signed by DigiCert, serial `0x080D08DC98895EAD846F537D17DBC7C1`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-27 07:45 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `3d_ising_completeness_all_energies_v4.pdf` | 1,313,673 | `f8b315adb1211d3d04143f3f6af01a134c3512f03375f5ccb2ca28e6fa3c755f` |
| `3d_ising_completeness_all_energies_v4.tex` | 399,201 | `f6dc3712517162bb5837d1aaf7edb84fd6f2b88f4c7ddba1f29f7bb659c43ca5` |
| `3d_ising_completeness_all_energies_v4_source.zip` | 319,397 | `bbb69e0d0c80b475c59276efb2d5e0e8a6b76cad7690b64a8f7180603eafa942` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `01b46cc80adb01d446156b94eea21b45cfc8fd2199bbdc4e27ff7782ecbea2a4`) at **`2026-12-27 07:45:29 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `3d_ising_completeness_all_energies_v4.pdf.tsr` certifies `3d_ising_completeness_all_energies_v4.pdf` (SHA-256 `f8b315adb1211d3d04143f3f6af01a134c3512f03375f5ccb2ca28e6fa3c755f`) at **`2026-12-27 07:45:29 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `01b46cc80adb01d446156b94eea21b45cfc8fd2199bbdc4e27ff7782ecbea2a4`) — **Pending Bitcoin confirmation — submitted 2026-12-27 07:45 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `3d_ising_completeness_all_energies_v4.pdf.ots` certifies `3d_ising_completeness_all_energies_v4.pdf` (SHA-256 `f8b315adb1211d3d04143f3f6af01a134c3512f03375f5ccb2ca28e6fa3c755f`) — **Pending Bitcoin confirmation — submitted 2026-12-27 07:45 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25678842
- **GitHub:** https://github.com/david44hello/paper_3d-ising-completeness-all-energies/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25678842`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_3d-ising-completeness-all-energies/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_3d-ising-completeness-all-energies`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_3d-ising-completeness-all-energies (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `3d_ising_completeness_all_energies_v4.pdf` and `3d_ising_completeness_all_energies_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
