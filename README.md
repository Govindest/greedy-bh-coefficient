# A smaller leading coefficient for greedy $B_h$-sets

Govind Ramanan, MathLab. First public release, November 28, 2026.

Let $g_0=0$. Given $g_0,\dots,g_n$, choose $g_{n+1}$ as the least larger integer for which sums of unordered $h$-multisets of marks are distinct. For every fixed integer $h\ge3$ there are constants $K_h\ge0$ and $N_h$ such that for all $n\ge N_h$,
$$
g_n\le
\frac{1-(h+1)2^{1-3h}}{(h-2)!(h+1)!}\,n^{2h-1}+K_hn^{2h-2}.
$$
In particular the $h=3$ upper coefficient is $21/512$, improving the $1/12$ bound in Section 2 of O'Bryant's paper. The argument counts the sign words of chronological rejection witnesses and rules out an explicit further family of those words. [O'Bryant (2025)](https://doi.org/10.37236/12977)

- [Manuscript PDF](snapshot/manuscript.pdf) and [LaTeX source](snapshot/manuscript.tex)
- [Lean theorem with full remainder](snapshot/Remainder.lean) and [limsup theorem](snapshot/Theorem.lean)
- [Independent audit](VERIFICATION.md) and [all 22 SHA-256 hashes](snapshot/SHA256SUMS)
- [Pinned dependencies and setup](DEPENDENCIES.md)

Run `bash verify.sh` from this directory with `OMA_FC` set to the pinned Formal Conjectures checkout. It checks the original file hashes and compiles every Lean module in a fresh temporary directory. The snapshot preserves the reviewed bytes, including the manuscript's review-stage label.

To our knowledge this improves the published fixed-order coefficient for $h\ge3$. The priority assessment is provisional. Lean verifies the mathematical statements, and the artifact has not been peer reviewed. [Literature notes](snapshot/LITERATURE.md)

## Contributions

Govind Ramanan directed the investigation, is the manuscript author, and authorized this release. OpenAI Codex and Anthropic Claude through Orca contributed to mathematical development and formalization. Claude's Fable-led session derived the ballot coefficient, supplied the Lean Dyck-word equivalence, and independently reviewed Codex's refined witness count and the final proof. Codex developed the chronological covering argument, marked late-rank saving, and end-to-end Lean integration. See the manuscript for the complete disclosure.
