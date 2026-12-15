# Exact path threshold • K.4 • proof
15 December 2026. Recovered from the original Work proof commands after the session reset and rebuilt. This supersedes the evidence gap in ASTRA_INTERRUPTED_K4_CHECKPOINT.md.

Zhang, *Path automata*, version 4, September 11, 2026, https://doi.org/10.5281/zenodo.22700387. Main pp. 1–2 and technical supplement p. 57. Signed integers 1−t through ℓ encode v_i as −i, J as 0, u_i as i. Boolean false is a. The theorem uses exactly the designated-state threshold with freely chosen distinct partner and one common word, even without synchronization. No upper or lower bounds from the paper are axioms.

For integers k≥2, ℓ=2k+j, 2k≤t≤k+floor(j/2), put h=t−k. The exact threshold of u_ℓ is ℓ+4k−1+e where

* e=0 if j<4h
* e=1 if j≥4h and t=2k
* e=2 if j≥4h and t>2k.

This includes both parities. The inequalities imply j≥2k. Thus the Lean hypotheses match the gap in K.4. Examples P(8,4,4) and P(12,4,8) give 15 and 20. This is a path-family result. It does not establish a general upper bound.

Use Lean 4.19.0 with Std and run sh replay.sh here. The files import in order Path, Lower, Exact, Upper. Read Gap.step, Gap.Exact and Gap.K4. The lower proof checks all inverse edges of a nine-part certificate, then inducts on a real word. The upper proof builds real witnesses. The optional Python generator used z3-solver to select branches of Lower.lean. Lean independently proves the selected branches using omega. Neither Z3 nor Python is needed for the proof. Run python gap.py for a separate finite BFS comparison.

Source SHA-256 from direct retrieval
main.pdf a3d9899e973a74e244fefaab10df9fa2e82272ad85a36009bb137f70acaa4bf7
technical_supplement.pdf a6a51b46800b09bfba8b858369fa06327d24a7927771b7a36b3ea0d013dc7b97
