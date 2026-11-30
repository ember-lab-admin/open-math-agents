import OMAStatements.S_arxiv_2302_14588
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_14588.main := by
  intro lam hlam M
  have hM : (0:ℝ) ≤ M := M.coe_nonneg
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (lam + 1) * (M + 1) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    positivity
  refine ⟨2 * K + 1, by linarith, ?_⟩
  intro n f hf x y a b ha hb
  unfold OMA.S_arxiv_2302_14588.separation
  have hL := hf.dist_le_mul x y
  rw [Real.dist_eq] at hL
  have hpq := (abs_le.mp hL).2
  generalize hv : f x + (f x - a) / lam - b = v
  have hd : 0 ≤ dist x y := dist_nonneg
  generalize dist x y = d at hd hpq ⊢
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (a - f x) / lam := ⟨_, rfl⟩
  have hu0 : 0 < u := by
    rw [hu]
    exact div_pos (by linarith) hlam
  have hs : a - f x = lam * u := by
    rw [hu, mul_div_cancel₀ _ hlam.ne']
  have hv' : v = f x - u - b := by
    rw [← hv, hu]
    ring
  have h1 : -v ≤ |v| := neg_le_abs v
  have h1' : v ≤ |v| := le_abs_self v
  have h2 : u ≤ |v| + M * d := by linarith
  have h3 : lam * u ≤ lam * (|v| + M * d) := mul_le_mul_of_nonneg_left h2 hlam.le
  have h4 : |a - b| ≤ K * (|v| + d) := by
    have hextra : 0 ≤ (lam + 1) * (M * |v| + d) := by positivity
    have e : K * (|v| + d)
        = (lam + 1) * (|v| + M * d) + (lam + 1) * (M * |v| + d) := by
      rw [hK]
      ring
    have e2 : (lam + 1) * (|v| + M * d)
        = lam * (|v| + M * d) + |v| + M * d := by ring
    have h5 : 0 ≤ lam * (|v| + M * d) := by positivity
    have h5' : 0 ≤ lam * u := mul_nonneg hlam.le hu0.le
    have h5'' : 0 ≤ (M : ℝ) * d := mul_nonneg hM hd
    have h0 : 0 ≤ |v| := abs_nonneg v
    rw [abs_le]
    constructor
    · linarith
    · linarith
  have h6 : (a - b) ^ 2 ≤ (K * (|v| + d)) ^ 2 := by
    rw [← sq_abs (a - b)]
    exact pow_le_pow_left₀ (abs_nonneg _) h4 2
  have h7 : (|v| + d) ^ 2 ≤ 2 * (v ^ 2 + d ^ 2) := by
    nlinarith [sq_nonneg (|v| - d), sq_abs v]
  have h8 : K ^ 2 * (|v| + d) ^ 2 ≤ K ^ 2 * (2 * (v ^ 2 + d ^ 2)) :=
    mul_le_mul_of_nonneg_left h7 (sq_nonneg K)
  have h9 : 0 ≤ (2 * K ^ 2 + 4 * K) * (d ^ 2 + v ^ 2) :=
    mul_nonneg (by nlinarith) (by positivity)
  have hC : 0 ≤ 2 * K + 1 := by linarith
  rw [← Real.sqrt_sq hC, ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  nlinarith [h6, h8, h9, sq_nonneg v]
