import Mathlib

/-! # MathOverflow 102180: spinor representation of the so(n,m) Lie algebra
Reading taken: the first precise question is whether the construction S = (i/4)[Γ, Γ] works
for arbitrary m (and n). That is, for all natural numbers m, n and all complex square matrices
Γ indexed by m+n values satisfying the Clifford relations, the matrices S satisfy exactly the
commutation relations written in the question.
The source writes the Clifford relation with a square bracket. It is read as the anticommutator,
since it is called the Clifford algebra (a commutator cannot equal a nonzero symmetric form).
The metric g is diagonal with m entries -1 followed by n entries +1; it equals its inverse.
Matrices may have any finite size d.
-/

namespace OMA.S_mo_102180

noncomputable def g (m n : ℕ) (μ ν : Fin (m + n)) : ℂ :=
  if μ = ν then (if μ.val < m then -1 else 1) else 0

noncomputable def S {k d : ℕ} (Γ : Fin k → Matrix (Fin d) (Fin d) ℂ) (μ ν : Fin k) :
    Matrix (Fin d) (Fin d) ℂ :=
  (Complex.I / 4) • (Γ μ * Γ ν - Γ ν * Γ μ)

theorem main : ∀ (m n d : ℕ) (Γ : Fin (m + n) → Matrix (Fin d) (Fin d) ℂ),
    (∀ μ ν, Γ μ * Γ ν + Γ ν * Γ μ = (2 * g m n μ ν) • (1 : Matrix (Fin d) (Fin d) ℂ)) →
    ∀ μ ν κ ρ,
      S Γ μ ν * S Γ κ ρ - S Γ κ ρ * S Γ μ ν =
        Complex.I • (g m n μ ρ • S Γ ν κ + g m n ν κ • S Γ μ ρ
          - g m n μ κ • S Γ ν ρ - g m n ν ρ • S Γ μ κ) := by
  sorry

end OMA.S_mo_102180
