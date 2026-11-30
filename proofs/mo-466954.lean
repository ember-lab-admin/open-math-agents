import OMAStatements.S_mo_466954
import Mathlib

open Polynomial

private theorem aux_not_ramified (L : Type*) [Field L] [Algebra ℚ_[3] L] (a b : L)
    (ha : a ^ 2 = 3) (hb : b ^ 2 = -3) :
    ¬ OMA.S_mo_466954.IsTotallyRamified 3 L := by
  intro h
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[3] L).injective
  letI : Algebra ℤ_[3] L :=
    ((algebraMap ℚ_[3] L).comp (algebraMap ℤ_[3] ℚ_[3])).toAlgebra
  obtain ⟨P, hP, hsurj⟩ := h
  have hi : (a * b / 3) ^ 2 = -1 := by
    rw [div_pow, mul_pow, ha, hb]
    norm_num
  have hint : IsIntegral ℤ_[3] (a * b / 3) := by
    refine ⟨X ^ 2 + C 1, monic_X_pow_add_C (1 : ℤ_[3]) two_ne_zero, ?_⟩
    rw [eval₂_add, eval₂_X_pow, eval₂_C, map_one, hi, neg_add_cancel]
  let j : integralClosure ℤ_[3] L := ⟨a * b / 3, hint⟩
  have hj : j ^ 2 = -1 := Subtype.ext (by simpa [j] using hi)
  obtain ⟨x, hx⟩ := hsurj (Ideal.Quotient.mk P j)
  have hx' : Ideal.Quotient.mk P (algebraMap ℤ_[3] (integralClosure ℤ_[3] L) x)
      = Ideal.Quotient.mk P j := hx
  have hmem : algebraMap ℤ_[3] (integralClosure ℤ_[3] L) (x ^ 2 + 1) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_pow, map_one, map_add, map_pow,
      map_one, hx', ← map_pow, hj, map_neg, map_one, neg_add_cancel]
  have h3 : ∀ c : ZMod 3, c ^ 2 + 1 ≠ 0 := by decide
  have hu : IsUnit (x ^ 2 + 1) := by
    by_contra hn
    have hm : x ^ 2 + 1 ∈ IsLocalRing.maximalIdeal ℤ_[3] :=
      (IsLocalRing.mem_maximalIdeal _).mpr hn
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_add, map_pow, map_one] at hm
    exact h3 _ hm
  exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P hmem (hu.map _))

private theorem aux_main :
    ¬ OMA.S_mo_466954.IsTotallyRamified 3
      (X ^ (2 * 2) - C (((3 : ℕ) : ℚ_[3]) ^ (2 * (2 - 1))) : ℚ_[3][X]).SplittingField := by
  set f : ℚ_[3][X] := X ^ (2 * 2) - C (((3 : ℕ) : ℚ_[3]) ^ (2 * (2 - 1))) with hf
  have : CharZero f.SplittingField :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[3] f.SplittingField).injective
  have hF : f.map (algebraMap ℚ_[3] f.SplittingField) = X ^ 4 - C 9 := by
    conv_lhs => arg 2; rw [hf]
    simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_pow, map_natCast]
    norm_num [map_ofNat]
  have hF0 : f.map (algebraMap ℚ_[3] f.SplittingField) ≠ 0 := by
    rw [hF]
    exact (monic_X_pow_sub_C (9 : f.SplittingField) (by norm_num : (4 : ℕ) ≠ 0)).ne_zero
  have key : ∀ c : f.SplittingField, c ^ 2 = 9 → ∃ a : f.SplittingField, a ^ 2 = c := by
    intro c hc
    have hdvd : (X ^ 2 - C c : f.SplittingField[X]) ∣
        f.map (algebraMap ℚ_[3] f.SplittingField) := by
      refine ⟨X ^ 2 + C c, ?_⟩
      rw [hF, ← hc, map_pow]
      ring
    have hs := Polynomial.Splits.of_dvd (SplittingField.splits f) hF0 hdvd
    have hd : (X ^ 2 - C c : f.SplittingField[X]).degree ≠ 0 := by
      rw [degree_X_pow_sub_C two_pos]
      norm_num
    obtain ⟨a, ha⟩ := Polynomial.Splits.exists_eval_eq_zero hs hd
    refine ⟨a, ?_⟩
    simpa [sub_eq_zero] using ha
  obtain ⟨a, ha⟩ := key 3 (by norm_num)
  obtain ⟨b, hb⟩ := key (-3) (by norm_num)
  exact aux_not_ramified _ a b ha hb

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466954.main) := by
  intro h
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact aux_main (h 3 2 le_rfl)
