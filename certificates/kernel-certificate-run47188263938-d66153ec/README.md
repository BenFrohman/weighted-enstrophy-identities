# Official CI kernel certificate: run 47188263938 on commit d66153ec

`kernel-certificate-run47188263938.zip` is the GitHub Actions artifact `kernel-certificate`
(artifact id 15766519478) from the push run of the workflow "Kernel certificate":

- Run: https://github.com/BenFrohman/weighted-enstrophy-identities/actions/runs/47188263938 (conclusion: success)
- Commit: d66153eca6cae69cff5279f09db57900a60bac68 (main, "Merge pull request #9 from BenFrohman/ga50-ci-layout")
- Run date: 2026-12-03 13:44 CT (19:44 UTC)
- Artifact expires on GitHub: 2027-03-03
- Zip SHA-256: a57e1a16bf0f7f79c6cfa60d7a6137b1ff20833068304b4452bf9b3a52ac5155

The zip is committed byte-for-byte as GitHub produced it (downloaded from the artifact API; its
members were checked against `gh run download` of the same artifact). The Lean sources, lakefile,
lake-manifest.json and lean-toolchain at d66153ec are identical to those on `main` when this file was added.

Contents (8 files, unmodified; SHA-256 of each in `SHA256SUMS.txt`):
KernelCertificateAudit.lean, axioms.raw.txt, axioms.txt, build.log, environment.txt, leanchecker.txt, modules.txt, sorry-scan.txt.

Result lines, quoted from the files:
- environment.txt: `lean-toolchain: leanprover/lean4:v4.30.0-rc1`
- build.log: `Build completed successfully (8273 jobs).`
- sorry-scan.txt: `RESULT: 0 hits`
- axioms.txt: `AUDIT PASS: 115 theorems in 8 modules depend only on propext, Classical.choice, Quot.sound (or on no axioms)`
- leanchecker.txt: `RESULT: 9 of 9 modules replayed through the kernel, 0 failures`

Why a zip and not the extracted files: the artifact's generated `KernelCertificateAudit.lean`
has no module header and is not a built module, so committing it extracted would put an
unbuilt `.lean` file in the tree. The zip keeps every artifact file exactly as CI produced it.

The older certificate files elsewhere in certificates/ (run 44034090289) are unchanged and kept as history.
