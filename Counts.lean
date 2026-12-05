module

public import Exceptional

@[expose] public section

/-! Exact finite counting bounds and their leading coefficients. -/

namespace MathLab.GreedyBh

def ballotBound (h n : ℕ) : ℕ :=
  (degree h).choose (h-2) * n.choose (degree h)

def witnessError (h n : ℕ) : ℕ :=
  (errorFactor h+1) * (n+1)^(degree h-1)

def excludedBox (h n : ℕ) : ℕ :=
  (h-1) * ((n/4).choose h * (n-n/2).choose (h-1))

noncomputable def ballotCoefficient (h : ℕ) : ℝ :=
  1 / ((h-2).factorial * (h+1).factorial : ℝ)

noncomputable def boxCoefficient (h : ℕ) : ℝ :=
  ((h-1:ℕ):ℝ) * ((1/4 : ℝ)^h * (1/2 : ℝ)^(h-1) / (h.factorial * (h-1).factorial : ℝ))

end MathLab.GreedyBh
