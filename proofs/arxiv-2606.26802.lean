import OMAStatements.S_arxiv_2606_26802
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_26802.main := by
  intro r d u hu hnd
  have h : ∀ b, ∃ i, u i = b ∧ ∀ j, u j = b → i ≤ j := by
    intro b
    obtain ⟨i, hi, hle⟩ := (wellFounded_lt (α := Fin (r + d))).has_min {i | u i = b} (hu b)
    exact ⟨i, hi, fun j hj => not_lt.mp (hle j hj)⟩
  choose m hm hmin using h
  have minj : Function.Injective m := by
    intro a b hab
    rw [← hm a, ← hm b, hab]
  let τ : Equiv.Perm (Fin r) := Tuple.sort m
  have hs : StrictMono (m ∘ τ) :=
    (Tuple.monotone_sort m).strictMono_of_injective (minj.comp τ.injective)
  refine ⟨τ.symm, ⟨⟨m ∘ τ, hs, fun a => ?_, fun a i hi => ?_⟩,
    fun i j hij h => hnd i j hij (τ.symm.injective h)⟩, ?_⟩
  · show τ.symm (u (m (τ a))) = a
    rw [hm, Equiv.symm_apply_apply]
  · exact hmin (τ a) i (by rw [← hi]; simp)
  · rintro σ ⟨⟨f, hf, hfa, hfmin⟩, -⟩
    have e : m ∘ σ.symm = f := by
      funext a
      apply le_antisymm
      · exact hmin _ _ ((Equiv.eq_symm_apply σ).mpr (hfa a))
      · exact hfmin a _ (by simp [hm])
    have hσ : Monotone (m ∘ σ.symm) := by
      rw [e]
      exact hf.monotone
    have h2 := Tuple.unique_monotone hσ hs.monotone
    have h3 : σ.symm = τ := Equiv.ext fun a => minj (congrFun h2 a)
    rw [← h3, Equiv.symm_symm]
