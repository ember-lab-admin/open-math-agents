import Mathlib

/-! # Escape points of Levy processes (MathOverflow 263496)
Claim formalized: for a domain D in R^d, x in D, and a Levy process X with triplet (b, 0, mu)
started at x, the probability that the left limit of X at the exit time of D lies in the
boundary of D is zero.

Reading taken, literally as in the source:
* d is a positive integer; a domain is an open connected set.
* b is an arbitrary vector and mu an arbitrary Levy measure (mu of {0} is zero and
  min(1, |y|^2) is integrable). The source puts no further condition on b or mu, so none is
  added; in particular mu may vanish. There is no Gaussian part.
* P_x is the law under which the process starts at x. A Levy process has independent and
  stationary increments, almost surely cadlag paths, and the Levy-Khintchine characteristic
  function with truncation on the closed unit ball.
* The exit time is the infimum of the times t > 0 with X_t outside D. The event requires this
  infimum to exist (finite exit time), to be positive (so that a left limit makes sense), and
  the left limit there to exist and lie in the topological boundary of D.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace OMA.S_mo_263496

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def IsLevyMeasure {d : ℕ} (μ : Measure (Space d)) : Prop :=
  μ {0} = 0 ∧ ∫⁻ y, ENNReal.ofReal (min 1 (‖y‖ ^ 2)) ∂μ < ⊤

noncomputable def levyExponent {d : ℕ} (b : Space d) (μ : Measure (Space d))
    (ξ : Space d) : ℂ :=
  Complex.I * ((inner ℝ b ξ : ℝ) : ℂ) +
    ∫ y, (Complex.exp (Complex.I * ((inner ℝ ξ y : ℝ) : ℂ)) - 1 -
      Complex.I * ((Set.indicator (Metric.closedBall (0 : Space d) 1)
        (fun z => (inner ℝ ξ z : ℝ)) y : ℝ) : ℂ)) ∂μ

structure IsLevyProcess {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → Space d) (x b : Space d) (μ : Measure (Space d)) : Prop where
  meas : ∀ t, Measurable (X t)
  start : ∀ᵐ ω ∂P, X 0 ω = x
  indep : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0), Monotone t →
    iIndepFun (fun i : Fin n => fun ω => X (t i.succ) ω - X (t i.castSucc) ω) P
  stationary : ∀ s t : ℝ≥0,
    IdentDistrib (fun ω => X (s + t) ω - X s ω) (fun ω => X t ω - X 0 ω) P P
  cadlag : ∀ᵐ ω ∂P, (∀ t, ContinuousWithinAt (fun s => X s ω) (Set.Ici t) t) ∧
    (∀ t, 0 < t → ∃ l, Tendsto (fun s => X s ω) (𝓝[<] t) (𝓝 l))
  fourier : ∀ (t : ℝ≥0) (ξ : Space d),
    ∫ ω, Complex.exp (Complex.I * ((inner ℝ ξ (X t ω - x) : ℝ) : ℂ)) ∂P =
      Complex.exp (((t : ℝ) : ℂ) * levyExponent b μ ξ)

def ExitsFromBoundary {d : ℕ} (D : Set (Space d)) (path : ℝ≥0 → Space d) : Prop :=
  ∃ τ : ℝ≥0, 0 < τ ∧ IsGLB {t : ℝ≥0 | 0 < t ∧ path t ∈ Dᶜ} τ ∧
    ∃ l ∈ frontier D, Tendsto path (𝓝[<] τ) (𝓝 l)

theorem main : ∀ (d : ℕ), 0 < d → ∀ (D : Set (Space d)) (x b : Space d)
    (μ : Measure (Space d)) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → Space d),
    IsOpen D → IsConnected D → x ∈ D → IsLevyMeasure μ → IsLevyProcess P X x b μ →
    P {ω | ExitsFromBoundary D (fun t => X t ω)} = 0 := by
  sorry

end OMA.S_mo_263496
