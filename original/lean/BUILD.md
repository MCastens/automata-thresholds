# Reproducing the sharp theorem

Use Lean 4.19.0, Lake 5.0.0, toolchain commit 6caaee842e94. The native Linux x86-64 toolchain archive used during development had SHA-256 6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe.

Extract the Lean archive into a new directory. Run these commands in the directory containing lakefile.toml with the pinned toolchain available.

    lean --version
    export LEAN_NUM_THREADS=2
    lake build
    sh check/replay.sh

The comparison results are in Comparison.lean. The main theorem is Alycon.M2_iff in Sharp.lean. Read Automata.lean first for the definitions. Extremal n K combines an upper bound for every eligible root with an attained minimum. unique_max makes this characterization unambiguous. The principal proof requires only the standard distribution. It neither queries an SMT solver nor trusts any downloaded model, external database, numerical certificate or finite census.

The proof has two branches.

* Attainment uses PhysicalBase, the sixteen Case modules and Potentials for the unified invariant, Words for matching words, Bridge and Bound for the finite-state encoding, Defects and Strong for the class conditions, and Sync and Instantiate for synchronization.
* Classify starts with component_classification. Indexing constructs maximal alternating paths. Closed, OnePath, JoinPath and Single cover the one-component case. For two paths, Paths and Projection interpret both phases at each position. Blocks, Cycle, Easy, Upper and Projected build the merger from the actual common-word execution. Coverage includes a standalone translation of the sharp arithmetic disjunction. Upper uses the target lemma and constructs the required witnesses directly.

The replay program starts each module from its own imports and rechecks the project declarations with Lean.Environment.replay. It rejects new logical axioms. Lean omits unsafe and partial compiler declarations from replay. Inspect the printed theorem dependencies as a separate check. This is the same Lean kernel, not an independently implemented verifier.

A single monolithic file for the potential exhausted available resources. The case split and two-thread build keep individual elaboration jobs manageable. The checked project uses no unfinished proof placeholders.

## Optional Mathlib audit

For the separate rank lemmas, with network access to Mathlib and its caches, from MathlibAudit run

    lake update
    lake exe cache get Mathlib/Data/Finset/Card.lean
    lake build RankAudit

The optional module was tested directly with Lean, setting LEAN_PATH to the parent build and official cache directories. Mathlib v4.19.0 and dependency archives at the revisions in its manifest were used after the Git transport failed certificate verification. The cache client omitted the unrelated ProofWidgets frontend download. The standard optional network bootstrap above has not been independently tested. The finite-image rank formulation and the list implementation are not formally equated. Neither enters the sharp theorem.
