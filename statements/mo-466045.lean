import Mathlib

/-! # Spacings of N uniform points on [0,1] are Dirichlet(1,...,1) (MathOverflow 466045)
Reading taken: X_1, ..., X_N are independent (the standard reading of the sample in the question),
each uniform on [0,1], so their joint law is the product measure. The vector of interval lengths is
(X_(1) - 0, X_(2) - X_(1), ..., 1 - X_(N)), with N+1 entries. Dirichlet(1,...,1) with N+1 parameters
is the law of (Y, 1 - sum Y), where Y has constant density Gamma(N+1) = N! on the set
{y in R^N : y_i >= 0, sum y_i <= 1}. The claim is stated for every natural number N
(N = 0 is the trivial one-interval case).
-/

namespace OMA.S_mo_466045

open MeasureTheory
open scoped ENNReal

/-- Lengths of the N+1 intervals cut out of [0,1] by the points x, taken in sorted order. -/
noncomputable def spacings (N : ℕ) (x : Fin N → ℝ) : Fin (N + 1) → ℝ := fun i =>
  (Fin.snoc (x ∘ Tuple.sort x) 1 : Fin (N + 1) → ℝ) i
    - (Fin.cons 0 (x ∘ Tuple.sort x) : Fin (N + 1) → ℝ) i

/-- The set of the first N coordinates of the probability simplex. -/
def cornerSimplex (N : ℕ) : Set (Fin N → ℝ) :=
  {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1}

/-- The Dirichlet(1,...,1) distribution with N+1 parameters. -/
noncomputable def dirichletOne (N : ℕ) : Measure (Fin (N + 1) → ℝ) :=
  Measure.map (fun y : Fin N → ℝ => (Fin.snoc y (1 - ∑ i, y i) : Fin (N + 1) → ℝ))
    ((N.factorial : ℝ≥0∞) • volume.restrict (cornerSimplex N))

theorem main : ∀ N : ℕ,
    Measure.map (spacings N) (Measure.pi fun _ : Fin N => volume.restrict (Set.Icc (0 : ℝ) 1))
      = dirichletOne N := by
  sorry

end OMA.S_mo_466045
