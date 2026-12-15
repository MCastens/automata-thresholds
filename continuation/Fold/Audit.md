# Alternating period, seven states

Read only the two transition tables and roots as input to the independent recomputation. Run python gen.py for the witnesses below and ../../lean/bin/lean Fold.lean for the kernel checks from this directory. Digits 0 and 1 denote a and b in reading order. The suffix is excluded from f.

|root|phase|R|C|suffix|pair|shortest prefix|
|---|---|---|---|---|---|---|
|4|0|13456|346|01|6,5|00100|
|4|1|03456|456|101|5,0|01000|
|0|0|012345|03|0|0,5|001010|
|0|1|012356|05|1|5,2|010100|

First, h=2 and r=2 give 4 < f=5. Letter a merges 4 with 2, so μ=1. Second, h=1 and r=4 give 5 < f=6 and 5 < μ=7 (0010100 merges 0 with 5). Both refute the fold bound. Only the second refutes the disjunction. Neither rules out a linear merger bound.

Lean checks closed Boolean instances, including closure, all ordered reachabilities within six letters, explicit reset words, root recurrence, exact phase sets and depths, both strict inequalities for f and exact distances. The following interpretation is mathematical, outside Lean. A recurrent vertex in a 14-vertex functional graph returns within 14 positive steps. Hence the two recurrent root orbits sampled through step 14 contain precisely their cycles. The least common entry time equals maximum depth since recurrence persists. By induction hit searches every word up to its fuel, testing the empty prefix then both possible first letters. Thus failure at n−1 and success at n prove exact distance for positive n. With empty suffix and singleton C this computes μ. The specific attaining pairs and prefixes above come from Python. Lean checks existence independently.
