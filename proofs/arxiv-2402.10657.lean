import OMAStatements.S_arxiv_2402_10657
import Mathlib

open MeasureTheory Set OMA.S_arxiv_2402_10657

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_10657.main := by
  intro ρ hρ hInt hMass M σM
  have hM : 0 < M := hMass
  have hπ := Real.pi_pos
  have hdef : σM = 3 / (32 * Real.pi * M ^ 2) := rfl
  have hnn : ∀ r : ℝ, 0 < r → 0 ≤ enclosedMass ρ r := by
    intro r hr
    unfold enclosedMass
    have : 0 ≤ ∫ t in (0:ℝ)..r, t ^ 2 * ρ t :=
      intervalIntegral.integral_nonneg hr.le
        (fun t ht => mul_nonneg (sq_nonneg t) (hρ t ht.1))
    positivity
  have hleM : ∀ r : ℝ, 0 < r → enclosedMass ρ r ≤ M := by
    intro r hr
    show 4 * Real.pi * _ ≤ 4 * Real.pi * _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [intervalIntegral.integral_of_le hr.le]
    apply setIntegral_mono_set hInt
    · exact (ae_restrict_mem measurableSet_Ioi).mono
        (fun t ht => mul_nonneg (sq_nonneg t) (hρ t (le_of_lt ht)))
    · exact Ioc_subset_Ioi_self.eventuallyLE
  have hlecap : ∀ σ : ℝ, (∀ t : ℝ, 0 ≤ t → ρ t ≤ σ) → ∀ r : ℝ, 0 < r →
      enclosedMass ρ r ≤ 4 * Real.pi * (σ * r ^ 3 / 3) := by
    intro σ hσ r hr
    unfold enclosedMass
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h1 : IntervalIntegrable (fun t => t ^ 2 * ρ t) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).2
        (hInt.mono_set Ioc_subset_Ioi_self)
    have h2 : IntervalIntegrable (fun t : ℝ => t ^ 2 * σ) volume 0 r :=
      (by fun_prop : Continuous fun t : ℝ => t ^ 2 * σ).intervalIntegrable _ _
    have h3 := intervalIntegral.integral_mono_on hr.le h1 h2
      (fun t ht => mul_le_mul_of_nonneg_left (hσ t ht.1) (sq_nonneg t))
    norm_num [intervalIntegral.integral_mul_const] at h3
    refine h3.trans (le_of_eq ?_)
    ring
  clear_value σM M
  have hσM : 0 < σM := by
    rw [hdef]
    positivity
  have hM0 : M ≠ 0 := hM.ne'
  have key : ∀ σ : ℝ, (∀ t : ℝ, 0 ≤ t → ρ t ≤ σ) → ∀ r : ℝ, 0 < r →
      2 * enclosedMass ρ r / r ≤ (σ / σM) ^ ((1 : ℝ) / 3) := by
    intro σ hσ r hr
    have hm := hnn r hr
    have h1 := hleM r hr
    have h2 := hlecap σ hσ r hr
    generalize enclosedMass ρ r = m at hm h1 h2 ⊢
    have hr0 : r ≠ 0 := hr.ne'
    have hx : 0 ≤ 2 * m / r := by positivity
    have h3 : (2 * m / r) ^ 3 ≤ σ / σM := by
      have e : σ / σM = 8 * (4 * Real.pi * (σ * r ^ 3 / 3)) * M ^ 2 / r ^ 3 := by
        rw [hdef]
        field_simp
        try ring
      rw [e, div_pow, show (2 * m) ^ 3 = 8 * m * m ^ 2 by ring]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num))
        (pow_le_pow_left₀ hm h1 2) (sq_nonneg _) (by linarith)
    calc 2 * m / r = ((2 * m / r) ^ 3) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
          norm_num
      _ ≤ (σ / σM) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) h3 (by norm_num)
  refine ⟨fun σ hσ _ r hr => key σ hσ r hr, fun σ hσ hlt r hr => ⟨key σ hσ r hr, ?_⟩, ?_⟩
  · have h0 : 0 ≤ σ := (hρ 0 le_rfl).trans (hσ 0 le_rfl)
    exact Real.rpow_lt_one (div_nonneg h0 hσM.le) ((div_lt_one hσM).2 hlt) (by norm_num)
  · intro hcap r hr heq
    have h1 := hleM r hr
    have h2 := hlecap σM hcap r hr
    have hm : enclosedMass ρ r = r / 2 := by
      rw [div_eq_one_iff_eq hr.ne'] at heq
      linarith
    have e : 4 * Real.pi * (σM * r ^ 3 / 3) = r ^ 3 / (8 * M ^ 2) := by
      rw [hdef]
      field_simp
      try ring
    rw [hm] at h1 h2
    rw [e, le_div_iff₀ (by positivity)] at h2
    have h3 : (2 * M) ^ 2 ≤ r ^ 2 := by
      have h5 : r * (4 * M ^ 2) ≤ r * r ^ 2 := by nlinarith
      have h6 := le_of_mul_le_mul_left h5 hr
      nlinarith
    have h4 : 2 * M ≤ r := (pow_le_pow_iff_left₀ (by positivity) hr.le two_ne_zero).1 h3
    linarith
