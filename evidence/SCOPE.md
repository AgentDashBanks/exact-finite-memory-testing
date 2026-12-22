# Provenance of the base replay

The local replay ran from 20 December 2026 at 07:13:30 to 22 December at 12:02:38 local time. Post-build checks concluded at 12:03:54. The project output began empty. The compiler and dependency cache were installed locally. No external reviewer is represented by these logs.

- Original referee ZIP SHA-256  b07397eef17f1694f219c15c07efc19167fd8a9d5776dc279ad6d6f609b411fb
- Original replay ZIP SHA-256  3e0afbf665aa1be8afa2277f611502a4299fa69b4dae9c683919337a939b742d

The original referee archive contained an earlier short note. Its digest in REPORT.txt and Renauld-Exact-Exponent-Referee.sha256 identifies the input archive for that build. The present ZIP has a different digest because of the revised paper, documentation and evidence. The 2,676 Lean sources, module manifest, rebuild runner, numerical example and toolchain pins are byte-for-byte copies. All seven files from the replay archive are included unchanged in this folder.

The finished.jsonl rows list a module name, local compiled-object SHA-256 and elapsed seconds. The compiled objects are intentionally excluded. verify.py checks the consistency of saved records with the distributed sources. A fresh Lean run is needed for independent verification.

## Full interval

The four files under extension/ were subsequently built against the completed base. The extension runner verifies all 2,676 previously recorded object digests before compilation. extension.json contains the source SHA-256, local object SHA-256 and elapsed seconds for each extension module. FullReview.log records both main statements and nine dependency reports. The article and documentation were revised for this edition. The current file digests are in SHA256SUMS.
