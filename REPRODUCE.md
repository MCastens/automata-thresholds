# Reproduction

Use Lean 4.19.0 and the pinned toolchain file. The main and continuation proofs use the standard Lean distribution. A separate optional Mathlib check is described in `original/lean/BUILD.md`. SMT and Python are unnecessary for the principal Lean theorems.

From the repository root run

    sh verify.sh

The script builds the original project, runs its module-by-module kernel replay, and compiles the continuation sources in a fresh directory. It also checks K.4 and the concrete rank example. The archived logs give the expected declaration names and transitive axioms. The use of classical logic and quotients is visible in those reports.

To rebuild both papers from the repository root with Tectonic run

    cd paper
    tectonic -X compile --outdir . Sharp_Two_Defect_Theorem.tex
    tectonic -X compile --outdir . Supplementary_Results.tex
    cd ..

To regenerate the diagram, run `python3 paper/draw_extremal_n12.py` with Matplotlib installed. The vector figure is included.

The Python checks use Python 3. For the baseline twenty-state case run `python3 original/checks/twenty.py`. Each evidence directory includes the commands for its own scripts, exact parameters, and recorded outputs in its historical note. The directed mutation searches are exploratory computations. Optional SMT obligations require the version in `original/requirements.txt`. Every shipped file is listed in `SHA256SUMS` except the manifest itself.

For K.4, `Path.lean` specifies the transition maps on signed integers. `Lower.lean` checks inverse transitions against a family of distance certificates. `Upper.lean` produces words attaining the lower bound. `gap.py` is a separate finite computation. The optional Python generator assisted with splitting cases in Lean, whose arithmetic proof is checked by the kernel.
