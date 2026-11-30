import OMAStatements.S_arxiv_1904_01188
import Mathlib

open OMA.S_arxiv_1904_01188

private theorem green_aux (K m M : ℝ) :
    Real.exp K * Real.exp (-K * (M - m)) + Real.exp (-K) * Real.exp (K * (M - m)) -
      Real.exp K * Real.exp (-K * (m + M)) - Real.exp (-K) * Real.exp (K * (m + M)) =
      4 * (Real.sinh (K * (1 - M)) * Real.sinh (K * m)) := by
  have h : ∀ a b c d : ℝ, a + b = c + d →
      Real.exp a * Real.exp b = Real.exp c * Real.exp d := by
    intro a b c d h
    rw [← Real.exp_add, ← Real.exp_add, h]
  rw [h K (-K * (M - m)) (K * (1 - M)) (K * m) (by ring),
    h (-K) (K * (M - m)) (-(K * (1 - M))) (-(K * m)) (by ring),
    h K (-K * (m + M)) (K * (1 - M)) (-(K * m)) (by ring),
    h (-K) (K * (m + M)) (-(K * (1 - M))) (K * m) (by ring),
    Real.sinh_eq, Real.sinh_eq]
  ring

private theorem green_key (K y z : ℝ) :
    Real.exp K * Real.exp (-K * |y - z|) + Real.exp (-K) * Real.exp (K * |y - z|) -
      Real.exp K * Real.exp (-K * (y + z)) - Real.exp (-K) * Real.exp (K * (y + z)) =
      4 * (Real.sinh (K * (1 - max y z)) * Real.sinh (K * min y z)) := by
  rcases le_total y z with h | h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact green_aux K y z
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h), add_comm y z]
    exact green_aux K z y

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_01188.main := by
  intro k _ y z _ _
  have h : greenKernel (k : ℝ) y z = greenKernel |(k : ℝ)| y z := by
    rcases abs_choice (k : ℝ) with h | h
    · rw [h]
    · rw [h]
      simp only [greenKernel, neg_mul, Real.sinh_neg, mul_neg, neg_neg]
  have h4 : (4 : ℝ) ≠ 0 := by norm_num
  rw [h, green_key, mul_assoc (4 : ℝ), mul_div_mul_left _ _ h4]
  rfl
