# Private Lean verification ledger

15 December 2026. This is the current verification supplement to the five source ZIPs in ALYCON_Astra_Review_Handoff_2026-12-15.zip. INPUTS.txt identifies them by SHA-256. Keep the original proof archive alongside this supplement. The other handoff archives contain the analytical derivations for comparison.

## Verified statements

| Source | Lean theorem or module | Meaning |
| --- | --- | --- |
| Sharp two-defect result | `Alycon.M2_iff` in the original project | For n ≥ 10, the maximum shortest designated merger is floor(3n/2)−3 among strongly connected synchronizing binary DFAs with exactly two state-letter entries failing local involution. |
| Joint pair cover | `Multi.phasePairCover` | For the actual periodic phase execution, L instructions reach a covered pair and M missing unordered pairs give a bound L+M+1, with a nonempty covered set. Both orientations are handled. |
| Projected fold and periodic transport | `Multi.actualPhaseBound`, `Multi.boundedEntry` | The suffix acts on real periodic orbits. With at most one inaccessible recurrent state in the phase and at least two recurrent states, the bound is L+h+1+D. The entry bound is the number of phases times the number of holes per phase. The theorem takes the finite phase lists and accessibility premises explicitly. |
| Alternating-period counterexamples | `Fold`, `Fold/Specification.lean`, `Fold/PhaseSemantics.lean`, `Fold/ArchivedExamples.lean` | The concrete phase data and minimum projected word lengths are checked. The word-length search is proved equivalent to quantification over all binary words through that length. Finite orbit and first-entry checkers have semantic proofs. The two 7-state witnesses refute the candidate f≤h+r, and the second refutes the disjunction with μ≤h+r. The 12-state archive witness has phase minima 6 and 4. The 8-state example has phase minima 5 and 5. |
| Recurrence gap | `Gap.properties`, `Gap.exactTransientCost`, `RecurrenceBounds.compressByDepth`, `RecurrenceBounds.anchoredExtension` | On the original finite DFA definitions, this family has designated threshold 1, anchor threshold n, and minimum positive-depth cost n for n≥3. It is strongly connected and synchronizing. Any word shorter than n returns the root after two applications. The general anchor construction adds at most n−1 letters. |
| Odd sharp family | `Physical.Odd.finiteThreshold`, `Physical.Odd.finiteRecurrenceCost` | On the original finite-state automaton, the exact anchored threshold is 4m−4+e and the exact recurrence cost is 3m−2. Both parity cases are checked. |
| Periodic obstruction | `Torus.officialFamily`, `Torus.parametersExist`, `Torus.prefixObstruction`, `Torus.verticalFiber`, `Torus.allRoots` | The actual finite DFA is strongly connected and synchronizing with designated threshold P−K+2. No prefix of length at most B followed by repeats of any nonempty word of length at most K can merge the root. Uniqueness holds within repeats as well. The vertical letter has one triple collision class and the rest are singletons. Every root has a merging word within 3(P−1)+1. The construction works for composite moduli. |

The canonical finite-state statements for the recurrence gap and periodic obstruction import the original `Automata.lean`. The proof operates on the same left-to-right word execution, designated merger, strong connectivity and synchronization definitions as the sharp result. The periodic phase modules generalize the alphabet and phase clock while still using concrete list execution. Finite certificates use kernel reduction and the proof of checker semantics clarifies what their computations mean.

## Outstanding obligations

- The odd-family anchored and recurrence proofs are complete for this family. An exact minimum period formula for other restricted repeated-word searches remains finite evidence.
- Multicycle refinements. The final combinatorial count of missing pairs by coverage buckets, the paper's numerical simplification of L, and a single finite-list assembly of all adaptive alternatives are still analytical. The checked transport, retraction and ascending argument establish the conditional bounds stated above. Neither the finite experiments nor the conditional lemmas settle universal coverage.
- Rank. The triple fiber is checked structurally. The arithmetic equality for the list-based `Alycon.rank` of the vertical letter has no standalone Lean statement here. The optional Mathlib rank audit in the original archive is separate from the main build.
- Finite experiments. The five archives and their result files are computational evidence. The verification covers the stated proofs and the targeted finite witnesses. It does not formalize the mutation searches or lift the observed shortest-power formula to all sizes.

## Reproduce

Use Lean 4.19.0 with the supplied lean-toolchain and the original Proof_and_Replication.zip. Unpack this supplement and the original archive to distinct directories. With Lean and Lake on PATH, run the following inside the supplement.

    sha256sum -c SHA256SUMS
    sh replay.sh /absolute/path/to/original/lean

The script builds the original project, replays its logical declarations, then compiles the supplement into a fresh temporary object directory in dependency order. Inspect extensions.log for the audited dependencies. The allowed transitive foundations are Lean's usual `propext`, `Classical.choice` and `Quot.sound`. The decisive finite certificate declarations use `decide +kernel`. Their logs distinguish axiom-free decisions from general theorems using classical logic. See also base.log and replay.log for the original audit and its reported unsafe or partial compiler declarations skipped in module replay. The sharp theorem's own axiom audit is independent of those skips.

check.log records the earlier handoff integrity and script replay. To rerun the Python evidence, provide hand/ (unpacked handoff and nested ZIPs expanded beside themselves) and src/ (separate originals) and run recheck.py from that directory. The comparison covered six outer hashes, 158 inner hashes, five bytewise copies, twelve Python programs and ten regenerated JSON result files. C++ mutation searches were preserved from the source archives.
