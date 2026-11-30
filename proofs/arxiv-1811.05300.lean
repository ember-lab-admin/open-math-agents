import OMAStatements.S_arxiv_1811_05300
import Mathlib

open OMA.S_arxiv_1811_05300

lemma freq_ge (n : ℕ) : 1 ≤ frequency n := by
  unfold frequency
  have h : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n + 1)
  have := Real.pi_gt_three
  nlinarith

lemma summ_freq (c : ℝ) (hc : 0 < c) :
    Summable (fun n => Real.exp (-c * frequency n ^ 2) / 2 * frequency n) := by
  have hr : 0 < c * Real.pi := mul_pos hc Real.pi_pos
  have h1 := Real.summable_pow_mul_exp_neg_nat_mul 1 hr
  have h0 := Real.summable_pow_mul_exp_neg_nat_mul 0 hr
  have h := ((h1.mul_left Real.pi).add (h0.mul_left (Real.pi / 2))).mul_left
    (Real.exp (-c * (Real.pi / 2)))
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) h
  · have : 0 ≤ frequency n := le_trans zero_le_one (freq_ge n)
    positivity
  · have hf := freq_ge n
    have he : Real.exp (-c * frequency n ^ 2) ≤ Real.exp (-c * frequency n) := by
      apply Real.exp_le_exp.mpr
      have hsq : frequency n ≤ frequency n ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hsq hc.le]
    refine le_trans (?_ : _ ≤ Real.exp (-c * frequency n) * frequency n) (le_of_eq ?_)
    · apply mul_le_mul_of_nonneg_right _ (by linarith)
      linarith [Real.exp_pos (-c * frequency n ^ 2)]
    · have e : -c * frequency n = -c * (Real.pi / 2) + -(c * Real.pi) * (n : ℝ) := by
        unfold frequency
        push_cast
        ring
      rw [e, Real.exp_add]
      unfold frequency
      push_cast
      ring

lemma key_deriv (c : ℝ) (hc : 0 < c) (a : ℕ → ℝ)
    (ha : ∀ n, |a n| ≤ Real.exp (-c * frequency n ^ 2) / 2) (f f' : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (b : ∀ x, |f x| ≤ 1) (b' : ∀ x, |f' x| ≤ 1) (x : ℝ) :
    HasDerivAt (fun z => ∑' n, a n * f (frequency n * z))
      (∑' n, a n * (f' (frequency n * x) * frequency n)) x := by
  have bound : ∀ n (r : ℝ), |r| ≤ 1 →
      ‖a n * (r * frequency n)‖ ≤ Real.exp (-c * frequency n ^ 2) / 2 * frequency n := by
    intro n r hr
    have h0 : 0 ≤ frequency n := le_trans zero_le_one (freq_ge n)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul (ha n) (mul_le_of_le_one_left h0 hr) (mul_nonneg (abs_nonneg _) h0)
      (by positivity)
  have hz : Summable (fun n => a n * f (frequency n * 0)) := by
    refine Summable.of_norm_bounded (summ_freq c hc) (fun n => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (ha n) ((b _).trans (freq_ge n)) (abs_nonneg _) (by positivity)
  refine hasDerivAt_tsum (summ_freq c hc) (fun n y => ?_) (fun n y => bound n _ (b' _)) hz x
  have h := ((hf (frequency n * y)).comp y
    ((hasDerivAt_id y).const_mul (frequency n))).const_mul (a n)
  simpa only [Function.comp_def, id_eq, mul_one] using h

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_05300.main := by
  intro δ t x y hδ ht _ _
  have hc : 0 < t * δ := mul_pos ht hδ
  have hw : ∀ (n : ℕ) (r : ℝ), |r| ≤ 1 →
      |heatWeight δ t n * r| ≤ Real.exp (-(t * δ) * frequency n ^ 2) / 2 := by
    intro n r hr
    have h0 : 0 ≤ heatWeight δ t n := by
      unfold heatWeight
      positivity
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_of_le_one_right h0 hr
  have L : ∀ (f f' : ℝ → ℝ), (∀ x, HasDerivAt f (f' x) x) → (∀ x, |f x| ≤ 1) →
      (∀ x, |f' x| ≤ 1) → deriv (fun z => kernel f δ t z y) x =
        ∑' n, heatWeight δ t n * f (frequency n * y) *
          (f' (frequency n * x) * frequency n) := by
    intro f f' hf b b'
    have e : (fun z => kernel f δ t z y) = fun z => ∑' n,
        heatWeight δ t n * f (frequency n * y) * f (frequency n * z) := by
      funext z
      exact tsum_congr fun n => mul_right_comm _ _ _
    rw [e]
    exact (key_deriv _ hc (fun n => heatWeight δ t n * f (frequency n * y))
      (fun n => hw n _ (b _)) f f' hf b b' x).deriv
  have R : ∀ (f f' : ℝ → ℝ), (∀ x, HasDerivAt f (f' x) x) → (∀ x, |f x| ≤ 1) →
      (∀ x, |f' x| ≤ 1) → deriv (fun z => kernel f δ t x z) y =
        ∑' n, heatWeight δ t n * f (frequency n * x) *
          (f' (frequency n * y) * frequency n) := by
    intro f f' hf b b'
    exact (key_deriv _ hc (fun n => heatWeight δ t n * f (frequency n * x))
      (fun n => hw n _ (b _)) f f' hf b b' y).deriv
  have ns : ∀ u : ℝ, |(-Real.sin u)| ≤ 1 := fun u => by
    rw [abs_neg]
    exact Real.abs_sin_le_one u
  constructor
  · rw [L Real.sin Real.cos Real.hasDerivAt_sin Real.abs_sin_le_one Real.abs_cos_le_one,
      R Real.cos (fun u => -Real.sin u) Real.hasDerivAt_cos Real.abs_cos_le_one ns, ← tsum_neg]
    exact tsum_congr fun n => by ring
  · rw [L Real.cos (fun u => -Real.sin u) Real.hasDerivAt_cos Real.abs_cos_le_one ns,
      R Real.sin Real.cos Real.hasDerivAt_sin Real.abs_sin_le_one Real.abs_cos_le_one, ← tsum_neg]
    exact tsum_congr fun n => by ring
