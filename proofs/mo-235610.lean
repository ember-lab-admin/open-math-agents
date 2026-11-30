import OMAStatements.S_mo_235610
import Mathlib

open Finset OMA.S_mo_235610

def wt235610 {R : Type} [CommSemiring R] (x y z : R) (p q : Fin 3) : R :=
  if q = 1 then 1 else if p = 1 then z else if q = p then x else y

lemma gf235610 {R : Type} [CommSemiring R] (x y z : R) {d s : ℕ} (v : Fin d → Fin 3)
    (hv : (nz v).card = s) :
    ∑ w : Fin d → Fin 3, x ^ (∑ i, if v i ≠ 1 ∧ w i = v i then (1:ℕ) else 0)
      * y ^ (∑ i, if v i ≠ 1 ∧ w i ≠ 1 ∧ w i ≠ v i then (1:ℕ) else 0)
      * z ^ (∑ i, if v i = 1 ∧ w i ≠ 1 then (1:ℕ) else 0)
    = (x + y + 1) ^ s * (1 + 2 * z) ^ (d - s) := by
  have h1 : ∀ p : Fin 3, ∑ c, wt235610 x y z p c
      = if p ≠ 1 then x + y + 1 else 1 + 2 * z := by
    intro p
    fin_cases p <;> simp [wt235610, Fin.sum_univ_three] <;> ring
  have h2 : ∀ p q : Fin 3, wt235610 x y z p q
      = x ^ (if p ≠ 1 ∧ q = p then (1:ℕ) else 0)
        * y ^ (if p ≠ 1 ∧ q ≠ 1 ∧ q ≠ p then (1:ℕ) else 0)
        * z ^ (if p = 1 ∧ q ≠ 1 then (1:ℕ) else 0) := by
    intro p q
    fin_cases p <;> fin_cases q <;> simp [wt235610]
  have e1 : univ.filter (fun i => v i ≠ 1) = nz v := rfl
  have e2 : univ.filter (fun i => ¬ v i ≠ 1) = (nz v)ᶜ := by
    ext i
    simp [nz]
  calc _ = ∑ w : Fin d → Fin 3, ∏ i, wt235610 x y z (v i) (w i) :=
        sum_congr rfl fun w _ => by
          simp only [h2, prod_mul_distrib, prod_pow_eq_pow_sum]
    _ = ∏ i, ∑ c, wt235610 x y z (v i) c :=
        (Fintype.prod_sum fun i c => wt235610 x y z (v i) c).symm
    _ = _ := by
        simp only [h1]
        rw [prod_ite, prod_const, prod_const, e1, e2, card_compl, Fintype.card_fin, hv]

lemma expand235610 {R : Type} [CommSemiring R] (x y z : R) (s n : ℕ) :
    (x + y + 1) ^ s * (1 + 2 * z) ^ n
    = ∑ a ∈ range (s+1), ∑ b ∈ range (s-a+1), ∑ t ∈ range (n+1),
      (s.choose a * (s-a).choose b * n.choose t * 2^t) • (x^a * y^b * z^t) := by
  have e1 : (x + y + 1) ^ s = ∑ a ∈ range (s+1), ∑ b ∈ range (s-a+1),
      x^a * y^b * ((s.choose a : R) * ((s-a).choose b : R)) := by
    rw [add_assoc, add_pow]
    refine sum_congr rfl fun a _ => ?_
    rw [add_pow, mul_sum, sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [one_pow]
    ring
  rw [e1, add_comm (1:R), add_pow, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [nsmul_eq_mul, one_pow, mul_pow]
  push_cast
  ring

lemma lin235610 (g : ℕ → ℕ → ℕ → ℕ) :
    ∃ L : MvPolynomial (Fin 3) ℕ →ₗ[ℕ] ℕ, ∀ a b t,
      L (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ t) = g a b t := by
  refine ⟨(MvPolynomial.basisMonomials (Fin 3) ℕ).constr ℕ
    (fun m => g (m 0) (m 1) (m 2)), fun a b t => ?_⟩
  have h : (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ t
      : MvPolynomial (Fin 3) ℕ) = MvPolynomial.basisMonomials (Fin 3) ℕ
        (Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 t) := by
    simp [MvPolynomial.coe_basisMonomials, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul]
  rw [h]
  refine (Module.Basis.constr_basis _ _ _ _).trans ?_
  simp [Finsupp.single_apply]

theorem OMA.solution : type_of% @OMA.S_mo_235610.main := by
  intro d s k v hv
  obtain ⟨L, hL⟩ := lin235610 (fun a b t =>
    if a + b + t = s ∧ ((a:ℤ) - b).natAbs = k then 1 else 0)
  have key := congrArg L ((gf235610 (MvPolynomial.X 0) (MvPolynomial.X 1)
    (MvPolynomial.X 2) v hv).trans (expand235610 _ _ _ s (d-s)))
  simp only [map_sum, map_nsmul, hL] at key
  have hM : M d s k v = ∑ w : Fin d → Fin 3,
      if (∑ i, if v i ≠ 1 ∧ w i = v i then (1:ℕ) else 0)
          + (∑ i, if v i ≠ 1 ∧ w i ≠ 1 ∧ w i ≠ v i then (1:ℕ) else 0)
          + (∑ i, if v i = 1 ∧ w i ≠ 1 then (1:ℕ) else 0) = s
        ∧ (((∑ i, if v i ≠ 1 ∧ w i = v i then (1:ℕ) else 0 : ℕ) : ℤ)
          - ((∑ i, if v i ≠ 1 ∧ w i ≠ 1 ∧ w i ≠ v i then (1:ℕ) else 0 : ℕ) : ℤ)).natAbs = k
      then 1 else 0 := by
    unfold M
    rw [card_filter]
    refine sum_congr rfl fun w _ => ?_
    have h3 : (nz w).card = (∑ i, if v i ≠ 1 ∧ w i = v i then (1:ℕ) else 0)
          + (∑ i, if v i ≠ 1 ∧ w i ≠ 1 ∧ w i ≠ v i then (1:ℕ) else 0)
          + (∑ i, if v i = 1 ∧ w i ≠ 1 then (1:ℕ) else 0) := by
      unfold nz
      rw [card_filter, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      have : ∀ p q : Fin 3, (if q ≠ 1 then (1:ℕ) else 0)
          = (if p ≠ 1 ∧ q = p then (1:ℕ) else 0)
            + (if p ≠ 1 ∧ q ≠ 1 ∧ q ≠ p then (1:ℕ) else 0)
            + (if p = 1 ∧ q ≠ 1 then (1:ℕ) else 0) := by decide
      exact this (v i) (w i)
    have h4 : ∑ i, signed (v i) * signed (w i)
        = ((∑ i, if v i ≠ 1 ∧ w i = v i then (1:ℕ) else 0 : ℕ) : ℤ)
          - ((∑ i, if v i ≠ 1 ∧ w i ≠ 1 ∧ w i ≠ v i then (1:ℕ) else 0 : ℕ) : ℤ) := by
      simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      have : ∀ p q : Fin 3, signed p * signed q
          = (if p ≠ 1 ∧ q = p then (1:ℤ) else 0)
            - (if p ≠ 1 ∧ q ≠ 1 ∧ q ≠ p then (1:ℤ) else 0) := by decide
      exact this (v i) (w i)
    rw [h3, h4]
  rw [hM, key]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  rw [mem_range] at ha hb
  rw [sum_eq_single (s-a-b)]
  · have e : a + b + (s-a-b) = s := by omega
    rw [e]
    by_cases h : ((a:ℤ) - b).natAbs = k <;> simp [h]
  · intro t _ ht
    rw [if_neg (fun h => ht (by have := h.1; omega)), smul_zero]
  · intro h
    rw [mem_range] at h
    rw [Nat.choose_eq_zero_of_lt (show d - s < s-a-b by omega)]
    simp
