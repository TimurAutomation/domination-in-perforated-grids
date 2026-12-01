# Preserved proof exports

File: [proof-exports.zip](https://github.com/TimurAutomation/domination-in-perforated-grids/releases/download/v1.0.0/proof-exports.zip)

SHA-256: fb9cba8165df683eb73a360887bcfa2ff3d5d15315d8d0aab62d071e612bb842

Size: 233033302 bytes. Contains 65 original proof exports and a byte-level manifest. The earlier and later archives were merged without changing their NDJSON bytes; 73 historical export-manifest entries were checked. It is a companion data archive in the public release. The archive contains 18 solution exports, 18 statement exports, 28 negative controls, and one graph export. On 1 December 2026 all 65 member hashes were revalidated, with no exact duplicate files.

Use replay_export.py with the archive, packet name and the pinned mathlib checkout. The archive's exact file hashes are checked before running Comparator. A new run can reproduce the theorem comparison without re-elaborating the source.
