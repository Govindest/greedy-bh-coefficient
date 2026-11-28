# Fixed-order greedy \(B_h\) sets

Private MathLab proof package. Release requires Govind Ramanan's authorization.

For a fixed integer \(h\ge3\), let \(g_0=0\), then choose each \(g_{n+1}\) as the smallest larger integer whose insertion preserves uniqueness of sums of \(h\)-multisets. The verified result is
\[
 g_n \le
 \frac{1-(h+1)2^{1-3h}}{(h-2)!(h+1)!}\,n^{2h-1}
 +O_h(n^{2h-2}).
\]

## Reproduce

Use Lean 4.33.1 and the Mathlib build pinned by Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Its Mathlib revision is `0df444a360eaa60ab8c11dca51a86af692955474`. With this dependency already built and its path assigned to `OMA_FC`, run

```sh
OMA_FC=/path/to/formal-conjectures bash verify.sh
```

The script builds modules in a fresh temporary directory, reports kernel axiom dependencies, and independently cross-checks small counts with Python 3. The build uses the pinned cache. The proof does not depend on the Python checks. To build the manuscript with standard LaTeX, run `pdflatex manuscript.tex` twice, or use `tectonic manuscript.tex`.

## Statements and proof structure

- `Theorem.lean` contains `finite_improved`, `box_ratio`, `improved_coefficient`, `strict_improvement`, and `ternary_coefficient`. The last theorem gives the explicit \(h=3\) bound \(21/512\).
- `Remainder.lean` contains `greedy_bound_with_remainder`. Its quantifiers give a real \(K\ge0\) and an integer \(N\) for every fixed \(h\ge3\), valid for every \(n\ge N\) with error at most \(Kn^{2h-2}\).
- `Greedy.lean` defines the least-legal-insertion sequence, with chronological collisions from `Rejection.lean`. `BallotDyck.lean`, `Words.lean`, and `WitnessBounds.lean` verify the sign-word obstruction and count. `Exceptional.lean` covers witnesses with smaller supports, `Leading.lean` recovers the leading slots, and `Cover.lean` counts the prefix and its suffix. `Counts.lean`, `Box.lean`, and `Limits.lean` remove the marked late-rank family and relate the exact counts to their leading coefficients.

The manuscript gives a self-contained mathematical proof and contribution disclosures. Claude/Fable obtained the ballot coefficient independently in MathLab, supplied the verified complementary Dyck-word equivalence, and reviewed the proof. OpenAI Codex developed the marked-slot saving and its Lean integration. [Manuscript](manuscript.pdf) · [Literature and priority](LITERATURE.md) · [Private curation draft](REGISTRATION_DRAFT.md)
