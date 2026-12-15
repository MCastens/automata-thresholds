# Results, definitions, and limits

A complete deterministic finite automaton has a finite state set, a finite alphabet and a transition map on each state-letter input. A word acts from left to right. Strong connectivity is reachability for every ordered pair. Synchronization means some common word maps the full state set to one state. The designated-state threshold is the least length of a common word sending a given state and some distinct initial state to the same image. All of the claims below specify any extra restrictions.

| Statement | Status and declaration |
| --- | --- |
| Sharp two-local-entry maximum for binary strongly connected synchronizing automata | `Alycon.M2_iff` proves the universal upper bound within the class and an attained minimum at every size from 10 onward. |
| Binary lower bound beyond coefficient 4/3 | `Alycon.twenty` checks the 20-state threshold 27. `Alycon.unbounded_gap` gives a diverging excess over 4n/3 along an infinite family. |
| Exact path-family threshold associated with K.4 | `Gap.K4` proves the formula under the stated integer parameter inequalities for the explicit signed-coordinate transition system. See the supplementary note for the statement and source-verification boundary. |
| Odd sharp family, anchored words | `Physical.Odd.finiteThreshold` gives the exact cost 4m−4+e on 2m+1 states for m≥5, with e=1 for even m and e=0 for odd m. An anchor is a common word fixing the selected partner and sending the root to it. |
| Odd sharp family, recurrence | `Physical.Odd.finiteRecurrenceCost` gives cost 3m−2. The cost of a word and a positive power taking its transient root to a recurrent state is the product of the word length and power. A shortest merging word achieves this in one application. |
| Separation between merger and transient costs | `Gap.properties` and `Gap.exactTransientCost` in the continuation prove a different family's merger threshold 1 and minimum anchor and positive-depth costs n. This module's namespace is independent of the K.4 proof. |
| Bounded-prefix repeated-period obstruction | `Torus.officialFamily` has strong connectivity, synchronization, exact designated threshold P−K+2, and rules out merger of the designated state by a prefix of length at most B followed by repetitions of a nonempty word of length at most K. `Torus.prefixObstruction` includes partial final repeats. |
| Periodic phase bounds | `Multi.phasePairCover` gives L+M+1 with nonempty covered pairs and M missing pairs. `Multi.actualPhaseBound` gives L+h+1+D under the stated all-but-one accessibility condition. The counting refinements and adaptive-period coverage observations in the historical notes have their own scope. |
| Conditional capacity and dense-subset compression | `Capacity.transfer` gives the bound under the explicit independence and capacity hypotheses. `Large.oneClique` and `Large.threeM` give the single-large-clique result. |
| Conditional safe transport | `RootTransport.chain_sound`, `RootTransport.guarded_step_sound` and related declarations check the supplied transport certificates and their composition. |
| Projection bounds fail in general | The Fold modules verify the seven-state counterexamples, the exact short-word reachability checker, and the archived eight- and twelve-state controls. |
| Rank-plus-length inequality for every shortest merger over arbitrary alphabets | `RankSeven.counterexample` gives a strongly connected synchronizing seven-state ternary example, a shortest word of length 9 and rank 5, and a different shortest word of rank 4. The example refutes the universal quantifier over shortest words. The existential and binary variants are separate questions. |

The main paper states its local entry test explicitly because “defect” is also used for corank in the literature. Anchoring and the recurrence cost are auxiliary problems defined in the supplementary note. Threshold, rank, corank, and common-word execution retain their ordinary meanings.

The historical notes document computations, failed hypotheses and analytical arguments. The theorem statements identify which results the kernel has checked. In particular the unrestricted upper bound in Conjecture 6 is unresolved.
