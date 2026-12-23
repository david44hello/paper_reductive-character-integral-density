# Cryptographic Timestamp Proof — paper_reductive-character-integral-density (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_reductive-character-integral-density (v2)`
- **Proof Package Generated:** `2026-12-23 11:47:38 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `941710a798597757343c77f8629186333150576a7f1bd6c4644068f070c49644`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 11:47:37 UTC** (signed by DigiCert, serial `0x46AB8FD9109B305F6DB65E8BD1F961E0`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 11:47 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `reductive_character_integral_density_v2_frozen.pdf` | 892,334 | `298c9bcfa3c455f576627eea2eb35e90c879dc182a4bc115b12c4c921af21cf3` |
| `reductive_character_integral_density_v2.tex` | 167,901 | `37311d34a246e05eca9b39faeef0d79dfd92f519d647559fedd70da9366b9a28` |
| `reductive_character_integral_density_v2_source.zip` | 51,866 | `e8e1f932d09816448d2686405f14d8e41e2863a47e58a7cd359a5fd075f33f5d` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `941710a798597757343c77f8629186333150576a7f1bd6c4644068f070c49644`) at **`2026-12-23 11:47:37 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `reductive_character_integral_density_v2_frozen.pdf.tsr` certifies `reductive_character_integral_density_v2_frozen.pdf` (SHA-256 `298c9bcfa3c455f576627eea2eb35e90c879dc182a4bc115b12c4c921af21cf3`) at **`2026-12-23 11:47:37 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `941710a798597757343c77f8629186333150576a7f1bd6c4644068f070c49644`) — **Pending Bitcoin confirmation — submitted 2026-12-23 11:47 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `reductive_character_integral_density_v2_frozen.pdf.ots` certifies `reductive_character_integral_density_v2_frozen.pdf` (SHA-256 `298c9bcfa3c455f576627eea2eb35e90c879dc182a4bc115b12c4c921af21cf3`) — **Pending Bitcoin confirmation — submitted 2026-12-23 11:47 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25563858
- **GitHub:** https://github.com/david44hello/paper_reductive-character-integral-density/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25563858`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_reductive-character-integral-density/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_reductive-character-integral-density`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `reductive_character_integral_density_v2_frozen.pdf` and `reductive_character_integral_density_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
