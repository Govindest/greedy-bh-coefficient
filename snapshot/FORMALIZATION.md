# Formal verification

The sources implement the zero-start least-legal-insertion rule with a multiset predicate. Every rejected integer is covered using its chronological prefix. The finite upper bound, the limsup comparison, the exact saving formula, the explicit h=3 specialization, and the remainder theorem all compile with Lean 4.33.1 and the pinned Mathlib.

`MathLab.GreedyBh.greedy_bound_with_remainder` states

```lean
theorem greedy_bound_with_remainder (h : ℕ) (hh : 3 ≤ h) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N : ℕ, ∀ n ≥ N,
      (greedy h n : ℝ) ≤ (ballotCoefficient h - boxCoefficient h) * (n : ℝ) ^ degree h +
        K * (n : ℝ) ^ (degree h - 1)
```

The finite case split holds for all natural \(n\). The remainder proof uses falling factorials and the one-unit error of each rounded rank cutoff. The asymptotic constants may depend on \(h\). There is no single relative saving independent of \(h\) in this formula.

The independent audit of the initial complete limsup snapshot is recorded in `claude-code/bh/AUDIT_codex_greedy_bh.md` under the shared research directory. See `STATUS.md` for the independent review status of the final remainder addition. [Reproduction](README.md)
