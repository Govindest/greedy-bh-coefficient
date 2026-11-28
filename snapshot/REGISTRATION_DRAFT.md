# Private draft for Formal Conjectures curation

Suggested title: Scope question for a machine-checked fixed-order greedy \(B_h\) coefficient bound

Would Formal Conjectures be interested in indexing a solved variant on the fixed-order growth of the greedy \(B_h\)-set? We have a new, independently checked research draft and a Lean 4 proof. It has not been peer reviewed. Would you prefer a citable manuscript and a Palomar registration before a formalization PR?

Let \(g_0=0\), and let \(g_{n+1}\) be the least integer greater than \(g_n\) whose insertion preserves uniqueness of sums of unordered \(h\)-multisets, with repetition. For every fixed integer \(h\ge3\), set \(d=2h-1\). The theorem is
\[
 \limsup_{n\to\infty} \frac{g_n}{n^d}
 \le \frac{1-(h+1)2^{1-3h}}{(h-2)!(h+1)!}.
\]
A second kernel-checked theorem, `MathLab.GreedyBh.greedy_bound_with_remainder`, gives the same upper coefficient with an additive \(O_h(n^{d-1})\) remainder. A fully defined Lean version of the limsup statement is in `MathLab.GreedyBh.improved_coefficient`. With `Theorem.lean` imported, its statement is

```lean
open Filter
open MathLab.GreedyBh

theorem greedy_bh_coefficient (h : ℕ) (hh : 3 ≤ h) :
    limsup (fun n : ℕ => (greedy h n : ℝ) / (n : ℝ) ^ degree h) atTop ≤
      ballotCoefficient h - boxCoefficient h :=
  improved_coefficient h hh
```

Section 2 of Kevin O'Bryant's 2025 paper gives the previous comparison coefficient \(1/(h!(h-1)!)\). The bound above improves it for each fixed \(h\ge3\). To our knowledge the improvement is new. This priority assessment is provisional. [O'Bryant's paper](https://doi.org/10.37236/12977)

The proof uses a chronological witness count, a ballot obstruction, and a further exclusion of sign words. Lean 4.33.1 and the pinned Mathlib version verify the complete limsup theorem using only `propext`, `Classical.choice`, and `Quot.sound`. OpenAI Codex and Anthropic Claude/Fable contributed to mathematical development, formalization, and independent review through Orca. Claude/Fable obtained the ballot coefficient and supplied the Dyck equivalence used in the Lean proof. Govind Ramanan directed the MathLab investigation.

The Left to Solve entry for O'Bryant's paper describes an unformalized conjecture about the fifth positive mark as \(h\) grows. Erdős #340 is a separate exponent conjecture for \(h=2\). This request concerns the fixed-order statement above. [O'Bryant catalogue brief](https://lefttosolve.com/p/arxiv-2312.10910/agent.txt) · [Erdős #340 catalogue brief](https://lefttosolve.com/p/Erdos340.erdos_340/agent.txt)

Add authorized manuscript and proof URLs before filing. Check the current curation instructions at filing time. [Formal Conjectures contributor guide](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) · [Left to Solve contributor guide](https://lefttosolve.com/join.txt)
