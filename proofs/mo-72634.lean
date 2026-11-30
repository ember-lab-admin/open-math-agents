import OMAStatements.S_mo_72634
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_72634.main) := by
  intro h
  obtain ⟨m, h1, h2, P, n, hm, ⟨hn, hs⟩, hP⟩ := h 2325 (by norm_num)
  have hc : Nat.clog 2 2325 ≤ 12 := Nat.clog_le_of_le_pow (by norm_num)
  have h5 : 2313 ≤ m := by omega
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 ^ k :=
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn.ne'
      (fun hd hdn => le_antisymm (hs _ hd hdn) hd.two_le)⟩
  have hPpos : 0 < P := by
    rcases Nat.eq_zero_or_pos P with h0 | h0
    · rw [h0, Nat.zero_mul] at hm
      omega
    · exact h0
  have hk : k < 12 := by
    by_contra hk
    have h3 : 2 ^ 12 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 2 ^ k ≤ m := by
      rw [hm]
      exact Nat.le_mul_of_pos_left _ hPpos
    norm_num at h3
    omega
  have hq : P = m / 2 ^ k := by
    rw [hm, Nat.mul_div_cancel _ (pow_pos (by norm_num : 0 < 2) k)]
  subst hq
  interval_cases k <;> interval_cases m <;> revert hm hP <;> norm_num
