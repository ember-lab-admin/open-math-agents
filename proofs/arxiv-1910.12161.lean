import OMAStatements.S_arxiv_1910_12161
import Mathlib

open Polynomial

private theorem logDeriv_prod_aux (z : ℂ) (s : Multiset ℂ) (hs : ∀ w ∈ s, z - w ≠ 0) :
    ((s.map fun w : ℂ => X - C w).prod).eval z ≠ 0 ∧
    ((s.map fun w : ℂ => X - C w).prod).derivative.eval z =
      ((s.map fun w : ℂ => X - C w).prod).eval z * (s.map fun w => 1 / (z - w)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    obtain ⟨h1, h2⟩ := ih (fun w hw => hs w (Multiset.mem_cons_of_mem hw))
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, derivative_mul,
      derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul,
      eval_sub, eval_X, eval_C]
    refine ⟨mul_ne_zero ha h1, ?_⟩
    have h3 : (z - a) * (1 / (z - a)) = 1 := mul_one_div_cancel ha
    rw [h2]
    linear_combination (-(eval z (s.map fun w : ℂ => X - C w).prod)) * h3

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_12161.main := by
  intro p z hz
  have hp : p = C p.leadingCoeff * (p.roots.map fun w : ℂ => X - C w).prod := by
    first
      | exact (IsAlgClosed.splits p).eq_prod_roots
      | exact (C_leadingCoeff_mul_prod_multiset_X_sub_C
          (splits_iff_card_roots.1 (IsAlgClosed.splits p))).symm
      | exact (C_leadingCoeff_mul_prod_multiset_X_sub_C
          IsAlgClosed.card_roots_eq_natDegree).symm
  have hc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (by
    rintro rfl
    simp at hz)
  have hs : ∀ w ∈ p.roots, z - w ≠ 0 := by
    intro w hw h
    rw [sub_eq_zero] at h
    rw [h] at hz
    exact hz (mem_roots'.1 hw).2
  obtain ⟨h1, h2⟩ := logDeriv_prod_aux z p.roots hs
  have e1 : p.eval z = p.leadingCoeff * ((p.roots.map fun w : ℂ => X - C w).prod).eval z := by
    conv_lhs => rw [hp]
    rw [eval_mul, eval_C]
  have e2 : p.derivative.eval z =
      p.leadingCoeff * ((p.roots.map fun w : ℂ => X - C w).prod).derivative.eval z := by
    conv_lhs => rw [hp]
    rw [derivative_C_mul, eval_mul, eval_C]
  rw [e1, e2, h2, mul_div_mul_left _ _ hc, mul_div_cancel_left₀ _ h1]
