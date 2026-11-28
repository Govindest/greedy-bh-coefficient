# Independent verification

**Audit on 2026-11-28, verified.** This public summary records the separate Anthropic Claude research session's review of the exact release snapshot. Claude verified all 22 [SHA-256 digests](snapshot/SHA256SUMS), rebuilt it with a clean temporary Lean output directory on the pinned Lean 4.33.1 and Mathlib, and confirmed that `verify.sh` exited successfully.

The reviewer checked that `MathLab.GreedyBh.greedy_bound_with_remainder` agrees with Theorem 1 of the manuscript. For every $h\ge3$ there exist $K\ge0$ and $N$ such that for every $n\ge N$, the bound is $g_n\le(C_h-D_h)n^{2h-1}+Kn^{2h-2}$, with the same least-legal-insertion sequence and coefficients. The reviewer checked the limsup theorem, the strict comparison with the ballot coefficient, the explicit $h=3$ specialization, and the independent finite computations.

The final theorem and its audited dependencies use only `propext`, `Classical.choice`, and `Quot.sound`. The mathematical audit checked the chronological witness condition, ballot count, separation of the rank blocks, injectivity of the marked-slot count, and the remainder estimates. The corresponding local build transcript is included. [Build transcript](VERIFICATION.log) · [Lean proof](snapshot/Remainder.lean) · [Manuscript](snapshot/manuscript.pdf)

This was an independent AI-assisted mathematical and kernel audit. Originality remains a provisional literature assessment. [Literature notes](snapshot/LITERATURE.md)
