import Mathlib

/-! # Is L^2(R, HS) the orthogonal sum of the spaces H_n (MathOverflow 464797)

Reading taken:
* The orthonormal basis e of L^2(R) (complex valued) is arbitrary, indexed by the naturals.
* The scaled vector at l is the class of x maps to sqrt(|l|) e_n(l x). At l = 0 it is zero
  (a null set, so irrelevant). The projection onto its span is v maps to <u, v> u, u the scaled
  vector, which has norm one for l nonzero.
* The squared Hilbert-Schmidt norm is the sum over k of the squared norms of A e_k.
* An element of L^2(R, S) is a map T with Hilbert-Schmidt values, weakly measurable
  (equivalent to strong measurability since S is separable, by Pettis), with finite integral
  of the squared Hilbert-Schmidt norm.
* The equality with the Hilbert direct sum of the H_n (which are mutually orthogonal) means that
  every element of L^2(R, S) is approximated in the L^2 norm by finite sums of elements of the H_n.
-/

namespace OMA.S_mo_464797

open MeasureTheory
open scoped ENNReal

abbrev HR : Type := Lp ℂ 2 (volume : Measure ℝ)

noncomputable def dil (l : ℝ) (g : HR) : ℝ → ℂ := fun x => (Real.sqrt |l| : ℂ) * g (l * x)

open scoped Classical in
noncomputable def scaled (e : HilbertBasis ℕ ℂ HR) (n : ℕ) (l : ℝ) : HR :=
  if h : MemLp (dil l (e n)) 2 volume then h.toLp (dil l (e n)) else 0

noncomputable def proj (e : HilbertBasis ℕ ℂ HR) (n : ℕ) (l : ℝ) : HR →L[ℂ] HR :=
  (innerSL ℂ (scaled e n l)).smulRight (scaled e n l)

noncomputable def hsSq (e : HilbertBasis ℕ ℂ HR) (A : HR →L[ℂ] HR) : ℝ≥0∞ :=
  ∑' k, ‖A (e k)‖ₑ ^ 2

def MemL2S (e : HilbertBasis ℕ ℂ HR) (T : ℝ → (HR →L[ℂ] HR)) : Prop :=
  (∀ x v : HR, AEStronglyMeasurable (fun l => inner ℂ x (T l v)) volume) ∧
  (∀ l, hsSq e (T l) < ⊤) ∧
  (∫⁻ l, hsSq e (T l)) < ⊤

theorem main : ∀ e : HilbertBasis ℕ ℂ HR, ∀ T : ℝ → (HR →L[ℂ] HR), MemL2S e T →
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∃ f : ℕ → ℝ → ℂ, (∀ n, MemLp (f n) 2 volume) ∧
      (∫⁻ l, hsSq e (T l - ∑ n ∈ Finset.range N, f n l • proj e n l)) < ε := by
  sorry

end OMA.S_mo_464797
