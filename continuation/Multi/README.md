# Periodic phase certificates

Multi.lean proves the parity-space argument over Boolean functions. Projection.lean verifies the finite permutation counting and constructs the retraction from the actual suffix. PeriodicPhase.lean builds the common instruction word from the phase walk. It proves that a periodic segment carries the recurrent set bijectively to the ending phase. Thus a second recurrent endpoint can be realized by a distinct original partner.

Read Multi.actualPhaseBound for the assumptions and the bound L+h+1+D. Read Multi.phasePairCover for the pair-cover theorem and Multi.boundedEntry for the uniform transient-depth bound. Recurrence and finite orbit lemmas are in FiniteOrbit.lean. The cardinality and coverage refinements that remain on paper are listed in REVIEW.md.
