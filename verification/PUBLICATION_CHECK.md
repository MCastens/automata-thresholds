# Publication checks

The preprint and supplementary note are the canonical PDFs in this repository. Their LaTeX sources and the diagram source are included. The primary paper gives the exact maximum only for the stated binary two-local-defect class. The general consequence excludes slope 4/3 with any fixed additive term. The unrestricted linear upper bound remains open. The K.4 statement has the scope of the transition system and parameter inequalities recorded in its note.

A fresh build of the bundled proof sources under Lean 4.19.0 uses `sh verify.sh`. The execution log is in `fresh-release-build.log`. The main theorem and the bundled continuation source files were unchanged by preparation of the final PDFs. The optional Mathlib audit is a separate documented target. The release pipeline also checks `SHA256SUMS` and reproduces the twenty-state example with Python.

The repository contains the automata paper, Lean source, mathematical replication code and data, and documentation. The separate private research record and the ALYCON interpretability code, models, and experiment data are outside this release. GitHub Actions is configured to replicate the local checks when the repository is pushed. Independent specialist review is pending.
