import OMAStatements.S_mo_109563
import Mathlib

open Matrix Filter OMA.S_mo_109563
open scoped Topology

lemma pnn {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : ∀ i j, 0 ≤ Q i j) (t : ℕ) :
    ∀ i j, 0 ≤ (Q^t) i j := by
  induction t with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ t ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hQ k j)

lemma mnn {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (hQ : ∀ i j, 0 ≤ Q i j)
    (hv : ∀ i, 0 ≤ v i) (m : ℕ) (i : Fin n) : 0 ≤ mass Q v m i := by
  simp only [mass, Matrix.vecMul, dotProduct]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hv k) (pnn Q hQ m k i)

lemma htot {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (m t : ℕ) :
    ∑ j, mass Q v (m+t) j = ∑ i, mass Q v m i * ∑ j, (Q^t) i j := by
  have h : mass Q v (m+t) = mass Q v m ᵥ* Q^t := by
    simp only [mass, pow_add, Matrix.vecMul_vecMul]
  rw [h]
  simp only [Matrix.vecMul, dotProduct, Finset.mul_sum]
  exact Finset.sum_comm

theorem OMA.solution : type_of% @OMA.S_mo_109563.main := by
  intro n Q v hQ _ hv hv1 hT
  have ht : Tendsto (fun m => ∑ j, mass Q v m j) atTop (𝓝 0) := hT
  have hev : ∀ᶠ t in atTop, ∀ i, (∃ m, 0 < mass Q v m i) → ∑ j, (Q^t) i j ≤ 1/2 := by
    rw [eventually_all]
    intro i
    by_cases hi : ∃ m, 0 < mass Q v m i
    · obtain ⟨m, hm⟩ := hi
      have h1 := ((tendsto_add_atTop_iff_nat m).2 ht).eventually (eventually_le_nhds (half_pos hm))
      filter_upwards [h1] with t h1 _
      have h3 : ∑ j, mass Q v (t+m) j ≤ mass Q v m i / 2 := h1
      have h2 : mass Q v m i * ∑ j, (Q^t) i j ≤ ∑ j, mass Q v (t+m) j := by
        rw [add_comm t m, htot]
        exact Finset.single_le_sum (f := fun k => mass Q v m k * ∑ j, (Q^t) k j)
          (fun k _ => mul_nonneg (mnn Q v hQ hv m k)
            (Finset.sum_nonneg fun j _ => pnn Q hQ t k j)) (Finset.mem_univ i)
      refine le_of_mul_le_mul_left ?_ hm
      linarith
    · exact Eventually.of_forall fun _ h => absurd h hi
  have hne : {l | halfBlock Q v l}.Nonempty := ((eventually_gt_atTop 0).and hev).exists
  obtain ⟨s, hs⟩ : ∃ s, IsLeast {l | halfBlock Q v l} s :=
    ⟨_, Nat.sInf_mem hne, fun l hl => Nat.sInf_le hl⟩
  have hk : ∀ k : ℕ, ∑ j, mass Q v (s*k) j ≤ (1/2 : ℝ)^k := by
    intro k
    induction k with
    | zero => simpa [mass] using hv1
    | succ k ih =>
      rw [Nat.mul_succ, htot, pow_succ]
      refine le_trans (Finset.sum_le_sum (g := fun i => mass Q v (s*k) i * (1/2))
        fun i _ => ?_) ?_
      · rcases (mnn Q v hQ hv (s*k) i).lt_or_eq with h | h
        · exact mul_le_mul_of_nonneg_left (hs.1.2 i ⟨_, h⟩) h.le
        · rw [← h, zero_mul, zero_mul]
      · rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right ih (by norm_num)
  have h2 : ∀ N : ℕ, (N:ℝ) ≤ 2^N := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      have : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
      push_cast
      rw [pow_succ]
      linarith
  refine ⟨s, hs, hk, fun ε hε => (hk ⌈ε⁻¹⌉₊).trans ?_⟩
  rw [one_div, inv_pow]
  exact inv_le_of_inv_le₀ hε ((Nat.le_ceil _).trans (h2 _))
