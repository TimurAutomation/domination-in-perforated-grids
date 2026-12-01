# Frame-gap historical configuration reconciliation

2026-12-01: an AI source reviewer flagged a mismatch in FrameRel-source.sha256.
The packaged normalized JSON had SHA-256 33b5441fc115fa132759777b84201524f7c93a7fcd76a315f77e33f4b5bf6649.
Re-serializing its parsed object using Windows PowerShell ConvertTo-Json -Depth 10 recovered exact historical bytes with SHA-256 b1297b65384151d092221ffb7c67d020da0ae9875f765ec4fecbaa8d4aa24c2d.
Parsed JSON equality confirmed, including challenge/solution module, target, allowed axioms and NanoDa option.
The historical configuration bytes are now restored. All 111 entries of the historical manifest matched in the local source tree against the restored configuration; the historical manifest itself was not edited.
This is a serialization-only correction, not a new proof check or mathematical change.
The companion proof export archive is separate; its actual SHA-256 matches EXPORT-ARCHIVE.md. The evidence/ and tools/ directories contain supplementary replay inputs omitted from the earlier review-only ZIP.