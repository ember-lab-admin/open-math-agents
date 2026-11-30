import OMAStatements.S_mo_353659
import Mathlib

open MvPolynomial OMA.S_mo_353659

lemma mo_step (D : Derivation ℚ (Poly 2) (Poly 2)) (P Q : Poly 2) (α β : ℚ)
    (h0 : D P = C α) (h1 : D Q = C β) (a b : ℕ) :
    D (P ^ a * Q ^ b) = (α * a) • (P ^ (a - 1) * Q ^ b) + (β * b) • (P ^ a * Q ^ (b - 1)) := by
  simp only [Derivation.leibniz, Derivation.leibniz_pow, h0, h1, MvPolynomial.smul_eq_C_mul,
    smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
  ring

lemma mo_level (D : Derivation ℚ (Poly 2) (Poly 2)) (P Q : Poly 2) (α β : ℚ)
    (h0 : D P = C α) (h1 : D Q = C β) (φ : Poly 2 →ₗ[ℚ] ℚ) (k m : ℕ) (hm : m = k + 1)
    (v w : ℕ → ℚ)
    (hv : ∀ a b : ℕ, φ (P ^ a * Q ^ b) = if a + b = k then v a else 0)
    (hw : ∀ a : ℕ, a ≤ m → w a = α * a * v (a - 1) + β * ((m - a : ℕ) : ℚ) * v a) :
    ∀ a b : ℕ, (φ.comp D.toLinearMap) (P ^ a * Q ^ b) = if a + b = m then w a else 0 := by
  intro a b
  show φ (D (P ^ a * Q ^ b)) = _
  rw [mo_step D P Q α β h0 h1, map_add, map_smul, map_smul, hv, hv, smul_eq_mul, smul_eq_mul]
  by_cases h : a + b = m
  · rw [if_pos h, hw a (by omega)]
    have hb : m - a = b := by omega
    rw [hb]
    congr 1
    · rcases Nat.eq_zero_or_pos a with ha | ha
      · simp [ha]
      · rw [if_pos (show a - 1 + b = k by omega)]
    · rcases Nat.eq_zero_or_pos b with hb' | hb'
      · simp [hb']
      · rw [if_pos (show a + (b - 1) = k by omega)]
  · rw [if_neg h]
    have z1 : α * a * (if a - 1 + b = k then v (a - 1) else 0) = 0 := by
      rcases Nat.eq_zero_or_pos a with ha | ha
      · simp [ha]
      · rw [if_neg (show ¬ (a - 1 + b = k) by omega), mul_zero]
    have z2 : β * b * (if a + (b - 1) = k then v a else 0) = 0 := by
      rcases Nat.eq_zero_or_pos b with hb | hb
      · simp [hb]
      · rw [if_neg (show ¬ (a + (b - 1) = k) by omega), mul_zero]
    rw [z1, z2, add_zero]

lemma mo_applyD (p : Poly 2) : applyD p =
    intervalDeriv 1 1 (intervalDeriv 1 1 (intervalDeriv 0 1 (intervalDeriv 0 1
      (intervalDeriv 0 0 (intervalDeriv 0 0 p))))) := rfl

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_353659.main) := by
  intro h
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have e0 : linearForm (0 : Fin 2) = 2 * X 0 - X 1 := by
    have f : Finset.univ.filter (fun j : Fin 2 =>
        j.val + 1 = (0 : Fin 2).val ∨ (0 : Fin 2).val + 1 = j.val) = {1} := by decide
    unfold linearForm
    rw [f, Finset.sum_singleton]
  have e1 : linearForm (1 : Fin 2) = 2 * X 1 - X 0 := by
    have f : Finset.univ.filter (fun j : Fin 2 =>
        j.val + 1 = (1 : Fin 2).val ∨ (1 : Fin 2).val + 1 = j.val) = {0} := by decide
    unfold linearForm
    rw [f, Finset.sum_singleton]
  have d00 : pderiv (0 : Fin 2) (linearForm (0 : Fin 2)) = (C 2 : Poly 2) := by
    rw [e0, two_mul, map_sub, map_add, pderiv_X_self, pderiv_X_of_ne h10]
    norm_num [map_ofNat]
  have d01 : pderiv (0 : Fin 2) (linearForm (1 : Fin 2)) = (C (-1) : Poly 2) := by
    rw [e1, two_mul, map_sub, map_add, pderiv_X_self, pderiv_X_of_ne h10]
    norm_num
  have d10 : pderiv (1 : Fin 2) (linearForm (0 : Fin 2)) = (C (-1) : Poly 2) := by
    rw [e0, two_mul, map_sub, map_add, pderiv_X_self, pderiv_X_of_ne h01]
    norm_num
  have d11 : pderiv (1 : Fin 2) (linearForm (1 : Fin 2)) = (C 2 : Poly 2) := by
    rw [e1, two_mul, map_sub, map_add, pderiv_X_self, pderiv_X_of_ne h01]
    norm_num [map_ofNat]
  have dS0 : (pderiv (0 : Fin 2) + pderiv (1 : Fin 2) : Derivation ℚ (Poly 2) (Poly 2))
      (linearForm (0 : Fin 2)) = C 1 := by
    rw [Derivation.add_apply, d00, d10, ← map_add]
    norm_num
  have dS1 : (pderiv (0 : Fin 2) + pderiv (1 : Fin 2) : Derivation ℚ (Poly 2) (Poly 2))
      (linearForm (1 : Fin 2)) = C 1 := by
    rw [Derivation.add_apply, d01, d11, ← map_add]
    norm_num
  have cP : constantCoeff (linearForm (0 : Fin 2)) = 0 := by
    rw [e0]
    simp
  have cQ : constantCoeff (linearForm (1 : Fin 2)) = 0 := by
    rw [e1]
    simp
  obtain ⟨φ, hφ⟩ : ∃ φ : Poly 2 →ₗ[ℚ] ℚ, ∀ p, φ p = constantCoeff p :=
    ⟨(aeval (fun _ : Fin 2 => (0 : ℚ))).toLinearMap, fun p => by
      simp [MvPolynomial.aeval_zero', MvPolynomial.aeval_zero]⟩
  have l0 : ∀ a b : ℕ, φ (linearForm (0 : Fin 2) ^ a * linearForm (1 : Fin 2) ^ b)
      = if a + b = 0 then (fun i => [(1 : ℚ)].getD i 0) a else 0 := by
    intro a b
    rw [hφ, map_mul, map_pow, map_pow, cP, cQ]
    cases a with
    | zero =>
      cases b with
      | zero => simp
      | succ b => simp
    | succ a => simp
  have l1 := mo_level (pderiv 1) _ _ (-1) 2 d10 d11 φ 0 1 rfl
    (fun i => [(1 : ℚ)].getD i 0) (fun i => [(2 : ℚ), -1].getD i 0) l0
    (by
      intro a ha
      interval_cases a <;> norm_num [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil])
  have l2 := mo_level (pderiv 1) _ _ (-1) 2 d10 d11 _ 1 2 rfl
    _ (fun i => [(8 : ℚ), -4, 2].getD i 0) l1
    (by
      intro a ha
      interval_cases a <;> norm_num [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil])
  have l3 := mo_level (pderiv 0 + pderiv 1) _ _ 1 1 dS0 dS1 _ 2 3 rfl
    _ (fun i => [(24 : ℚ), 0, -6, 6].getD i 0) l2
    (by
      intro a ha
      interval_cases a <;> norm_num [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil])
  have l4 := mo_level (pderiv 0 + pderiv 1) _ _ 1 1 dS0 dS1 _ 3 4 rfl
    _ (fun i => [(96 : ℚ), 24, -12, -12, 24].getD i 0) l3
    (by
      intro a ha
      interval_cases a <;> norm_num [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil])
  have l5 := mo_level (pderiv 0) _ _ 2 (-1) d00 d01 _ 4 5 rfl
    _ (fun i => [(-480 : ℚ), 96, 132, -48, -120, 240].getD i 0) l4
    (by
      intro a ha
      interval_cases a <;> norm_num [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil])
  have l6 := mo_level (pderiv 0) _ _ 2 (-1) d00 d01 _ 5 6 rfl
    _ (fun i => [(2880 : ℚ), -1440, -144, 936, -144, -1440, 2880].getD i 0) l5
    (by
      intro a ha
      interval_cases a <;> norm_num [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil])
  have i00 : ∀ q : Poly 2, intervalDeriv 0 0 q = pderiv 0 q := by
    intro q
    have f : Finset.univ.filter (fun k : Fin 2 => 0 ≤ k ∧ k ≤ 0) = {0} := by decide
    unfold intervalDeriv
    rw [f, Finset.sum_singleton]
  have i11 : ∀ q : Poly 2, intervalDeriv 1 1 q = pderiv 1 q := by
    intro q
    have f : Finset.univ.filter (fun k : Fin 2 => 1 ≤ k ∧ k ≤ 1) = {1} := by decide
    unfold intervalDeriv
    rw [f, Finset.sum_singleton]
  have i01 : ∀ q : Poly 2, intervalDeriv 0 1 q
      = (pderiv (0 : Fin 2) + pderiv (1 : Fin 2) : Derivation ℚ (Poly 2) (Poly 2)) q := by
    intro q
    have f : Finset.univ.filter (fun k : Fin 2 => 0 ≤ k ∧ k ≤ 1) = {0, 1} := by decide
    unfold intervalDeriv
    rw [f, Finset.sum_pair h01, Derivation.add_apply]
  have key : ∃ L : Poly 2 →ₗ[ℚ] ℚ, (∀ p, constantCoeff (applyD p) = L p) ∧
      ∀ a b : ℕ, L (linearForm (0 : Fin 2) ^ a * linearForm (1 : Fin 2) ^ b)
        = if a + b = 6 then [(2880 : ℚ), -1440, -144, 936, -144, -1440, 2880].getD a 0
          else 0 := by
    refine ⟨_, ?_, l6⟩
    intro p
    rw [mo_applyD]
    simp only [i00, i01, i11, ← hφ]
    rfl
  obtain ⟨L, hL, hT⟩ := key
  have fs : ∀ (i : Fin 2) (s : ℕ), factor i s = ∑ m ∈ Finset.range 7,
      ((3 : ℚ) ^ (m + s) / ((m + s).factorial : ℚ)) • linearForm i ^ m := by
    intro i s
    have hy : (i.val + 1) * (2 - i.val) + 1 = 3 := by
      fin_cases i <;> rfl
    show (∑ m ∈ Finset.range 7, C ((((i.val + 1) * (2 - i.val) + 1 : ℕ) : ℚ) ^ (m + s)
      / ((m + s).factorial : ℚ)) * linearForm i ^ m) = _
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [hy, MvPolynomial.smul_eq_C_mul, Nat.cast_ofNat]
  have prodval : ∀ s t : ℕ, L (factor (0 : Fin 2) s * factor (1 : Fin 2) t)
      = ∑ a ∈ Finset.range 7, ∑ b ∈ Finset.range 7,
        ((3 : ℚ) ^ (a + s) / ((a + s).factorial : ℚ))
          * ((3 : ℚ) ^ (b + t) / ((b + t).factorial : ℚ))
          * (if a + b = 6 then [(2880 : ℚ), -1440, -144, 936, -144, -1440, 2880].getD a 0
             else 0) := by
    intro s t
    rw [fs, fs, Finset.sum_mul_sum, map_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, hT, smul_eq_mul, smul_eq_mul]
    ring
  have z : constantCoeff (applyD (factor (0 : Fin 2) 1 * factor (1 : Fin 2) 1
      - factor (0 : Fin 2) 2 * factor (1 : Fin 2) 1)) = 0 := by
    rw [hL, map_sub, prodval, prodval]
    norm_num [Finset.sum_range_succ, Nat.factorial, List.getD_cons_zero, List.getD_cons_succ]
  have bad := h 2 le_rfl 0
  simp only [Fin.prod_univ_two, if_neg h10, if_true] at bad
  exact absurd bad (by rw [z]; exact lt_irrefl _)
