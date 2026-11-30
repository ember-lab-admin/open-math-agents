import Mathlib

/-! # MathOverflow 452695: a harmonic function with a linear upper bound is affine
Reading taken: the asker's conjecture. For every dimension d (d = 0 included, where it is trivial),
every u : R^d → R that is harmonic on all of R^d (C^2 with vanishing Laplacian, Mathlib's
`InnerProductSpace.HarmonicOnNhd` on the whole space), and such that there exist real α, β with
u x ≤ α‖x‖ + β for all x (only an upper bound, α and β of any sign), there is a vector l with
u x = ⟨l, x⟩ + u 0 for all x. The norm is the Euclidean norm. The request for a probabilistic
proof concerns the method only and is not part of the statement.
-/

namespace OMA.S_mo_452695

theorem main : ∀ (d : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ),
    InnerProductSpace.HarmonicOnNhd u Set.univ →
    (∃ α β : ℝ, ∀ x, u x ≤ α * ‖x‖ + β) →
    ∃ l : EuclideanSpace ℝ (Fin d), ∀ x, u x = inner ℝ l x + u 0 := by
  sorry

end OMA.S_mo_452695
