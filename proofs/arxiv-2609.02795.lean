import OMAStatements.S_arxiv_2609_02795
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_02795.main := by
  intro h hC _ h0
  have hc : Continuous h := hC.continuous
  obtain ⟨d, hd, H⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := ((0 : ℝ), (0 : ℝ))))
    (h (0, 0) / 2) (by linarith)
  refine ⟨min (d / 2) 1, lt_min (by linarith) one_pos, min_le_right _ _, ?_⟩
  have hb : ∀ ξ t : ℝ, |ξ| ≤ min (d / 2) 1 → |t| ≤ min (d / 2) 1 →
      h (0, 0) / 2 ≤ h (ξ, t) ∧ h (ξ, t) ≤ 2 * h (0, 0) := by
    intro ξ t hξ ht
    have hm : min (d / 2) 1 < d := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hdist : dist (ξ, t) ((0 : ℝ), (0 : ℝ)) < d := by
      rw [Prod.dist_eq]
      simp only [Real.dist_eq, sub_zero]
      exact max_lt (lt_of_le_of_lt hξ hm) (lt_of_le_of_lt ht hm)
    have := H hdist
    rw [Real.dist_eq, abs_lt] at this
    constructor <;> linarith [this.1, this.2]
  intro ξ σ hξ hσ
  have hs : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      h (0, 0) / 2 ≤ h (ξ, σ * x) ∧ h (ξ, σ * x) ≤ 2 * h (0, 0) := by
    intro x hx
    apply hb ξ _ hξ
    rw [abs_mul, abs_of_nonneg hx.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hx.2).trans hσ
  have hg : Continuous (fun x : ℝ => h (ξ, σ * x)) := hc.comp (by fun_prop)
  have e1 : OMA.S_arxiv_2609_02795.H₁ h ξ σ
      = σ * ∫ x in (0 : ℝ)..1, ξ * h (ξ, σ * x) := by
    have := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
      (f := fun t => ξ * h (ξ, t)) σ
    simp only [mul_zero, mul_one] at this
    exact this.symm
  have e2 : OMA.S_arxiv_2609_02795.H₂ h ξ σ
      = σ ^ 2 * ∫ x in (0 : ℝ)..1, x * h (ξ, σ * x) := by
    have := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
      (f := fun t => t * h (ξ, t)) σ
    simp only [mul_zero, mul_one, mul_assoc, intervalIntegral.integral_const_mul] at this
    unfold OMA.S_arxiv_2609_02795.H₂
    rw [← this]
    ring
  have hint : ∀ c : ℝ, ∫ x in (0 : ℝ)..1, x * c = c / 2 := by
    intro c
    rw [intervalIntegral.integral_mul_const]
    norm_num <;> ring
  have lo : ∫ x in (0 : ℝ)..1, x * (h (0, 0) / 2)
      ≤ ∫ x in (0 : ℝ)..1, x * h (ξ, σ * x) :=
    intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (continuous_id.mul hg) _ _)
      (fun x hx => mul_le_mul_of_nonneg_left (hs x hx).1 hx.1)
  have up : ∫ x in (0 : ℝ)..1, x * h (ξ, σ * x)
      ≤ ∫ x in (0 : ℝ)..1, x * (2 * h (0, 0)) :=
    intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (continuous_id.mul hg) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (fun x hx => mul_le_mul_of_nonneg_left (hs x hx).2 hx.1)
  rw [hint] at lo up
  refine ⟨hb ξ σ hξ hσ, ?_, ?_, ?_⟩
  · have hI : ‖∫ x in (0 : ℝ)..1, ξ * h (ξ, σ * x)‖
        ≤ |ξ| * (2 * h (0, 0)) * |(1 : ℝ) - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hx
      have := hs x (Set.Ioc_subset_Icc_self hx)
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by linarith [this.1] : 0 ≤ h (ξ, σ * x))]
      exact mul_le_mul_of_nonneg_left this.2 (abs_nonneg _)
    simp only [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at hI
    rw [e1]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hI (abs_nonneg σ)).trans_eq (by ring)
  · rw [e2]
    nlinarith [mul_le_mul_of_nonneg_left lo (sq_nonneg σ)]
  · rw [e2]
    nlinarith [mul_le_mul_of_nonneg_left up (sq_nonneg σ)]
