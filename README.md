# Compress-with-another thresholds in finite automata

Research and replication package prepared by Michael Castens for specialist review, December 2026.

[Read the preprint](paper/Sharp_Two_Defect_Theorem.pdf) · [Results and scope](RESULTS.md) · [Reproduction instructions](REPRODUCE.md)

The main paper proves the exact extremal threshold

$$
M_2(n)=\lfloor 3n/2\rfloor-3,\qquad n\ge 10,
$$

for strongly connected synchronizing binary automata with exactly two state-letter inputs $(x,a)$ satisfying $\delta(\delta(x,a),a)\ne x$. Transformation rank is the cardinality of the image, and corank is the number of states minus rank.

The repository also contains a separate calculation for Zhang's path family, the exact odd-family anchoring and recurrence costs, conditional bounds using periodic phase graphs, and counterexamples to restricted proof strategies. Szykuła's unrestricted linear bound remains open.

| Location | Contents |
| --- | --- |
| `paper/` | Ten-page preprint, editable LaTeX, bibliography, and supplementary note |
| `original/lean/` | Pinned Lean 4 development of the sharp theorem and its unrestricted lower-bound consequences |
| `original/checks/` | Pair-automaton replay, earlier SMT formulations, and finite evidence |
| `continuation/` | Lean developments and replay driver for the additional theorems |
| `k4/` | Signed-coordinate path theorem, formal proof, and independent computation |
| `capacity/`, `conditional-transport/` | Dense-subset compression and conditional transport proofs |
| `rank-counterexample/` | Seven-state ternary example distinguishing ranks attained by shortest mergers |
| `evidence/` | Four historical continuation packages in unpacked form, with data, code, and notes |
| `verification/` | Kernel dependency reports, build logs, and reproducibility evidence |

## The extremal construction

![Twelve-state example with two alternating paths joined by directed terminal exits.](paper/extremal_n12.png)

The designated state is $B_0$. In this example, label $0$ starts the upper path at $A_0$ and label $1$ starts the lower path at $B_0$. The dashed arrows are the two terminal exits.

## Provenance

The automata questions grew out of testing ideas about what information a computation preserves. This repository concerns finite automata and uses explicit transition tables or specified parameterized families. It contains no proprietary model weights, datasets, interpretability code, or experimental logs from the separate ALYCON program. OpenAI ChatGPT and Codex assisted with discovery, proofs, implementation, computations, and writing. The proofs and reproducible artifacts are available for specialist scrutiny. The Lean checks use the Lean kernel and its stated foundations. Independent academic peer review is pending.
