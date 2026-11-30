import OMAStatements.S_mo_209995
import Mathlib

open MeasureTheory
open scoped ENNReal

lemma markov_count {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (s : Finset ι)
    (B : ι → Set Ω) (hB : ∀ i ∈ s, MeasurableSet (B i)) (β : ℝ≥0∞)
    (hβ : ∀ i ∈ s, μ (B i) ≤ β) (S : Set Ω) (m : ℕ)
    (h : ∀ x ∈ S, ∃ t : Finset ι, t ⊆ s ∧ m ≤ t.card ∧ ∀ i ∈ t, x ∈ B i) :
    (m : ℝ≥0∞) * μ S ≤ (s.card : ℝ≥0∞) * β := by
  have hf : Measurable (fun x => ∑ i ∈ s, (B i).indicator (1 : Ω → ℝ≥0∞) x) :=
    Finset.measurable_sum s (fun i hi => measurable_one.indicator (hB i hi))
  have hS : S ⊆ {x | (m : ℝ≥0∞) ≤ ∑ i ∈ s, (B i).indicator (1 : Ω → ℝ≥0∞) x} := by
    intro x hx
    obtain ⟨t, hts, hm, ht⟩ := h x hx
    show (m : ℝ≥0∞) ≤ ∑ i ∈ s, (B i).indicator (1 : Ω → ℝ≥0∞) x
    calc (m : ℝ≥0∞) ≤ (t.card : ℝ≥0∞) := Nat.cast_le.2 hm
      _ = ∑ i ∈ t, (B i).indicator (1 : Ω → ℝ≥0∞) x := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]
        exact Finset.sum_congr rfl (fun i hi => by simp [Set.indicator_of_mem (ht i hi)])
      _ ≤ ∑ i ∈ s, (B i).indicator (1 : Ω → ℝ≥0∞) x := Finset.sum_le_sum_of_subset hts
  calc (m : ℝ≥0∞) * μ S
      ≤ (m : ℝ≥0∞) * μ {x | (m : ℝ≥0∞) ≤ ∑ i ∈ s, (B i).indicator (1 : Ω → ℝ≥0∞) x} :=
        mul_le_mul' le_rfl (measure_mono hS)
    _ ≤ ∫⁻ x, ∑ i ∈ s, (B i).indicator (1 : Ω → ℝ≥0∞) x ∂μ := mul_meas_ge_le_lintegral hf _
    _ = ∑ i ∈ s, ∫⁻ x, (B i).indicator (1 : Ω → ℝ≥0∞) x ∂μ :=
        lintegral_finset_sum s (fun i hi => measurable_one.indicator (hB i hi))
    _ = ∑ i ∈ s, μ (B i) :=
        Finset.sum_congr rfl (fun i hi => lintegral_indicator_one (hB i hi))
    _ ≤ ∑ i ∈ s, β := Finset.sum_le_sum hβ
    _ = (s.card : ℝ≥0∞) * β := by rw [Finset.sum_const, nsmul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_mo_209995.main := by
  intro Ω _ μ _ n k A hA α h1 h2 S
  refine ⟨?_, fun _ => ?_⟩
  · have key := markov_count μ Finset.univ A (fun i _ => hA i) α (fun i _ => h1 i) S k
      (fun x hx => by
        have hx' : k ≤ (OMA.S_mo_209995.hits A x).card := hx
        refine ⟨OMA.S_mo_209995.hits A x, Finset.subset_univ _, hx', fun i hi => ?_⟩
        simpa [OMA.S_mo_209995.hits] using hi)
    simpa using key
  · have key := markov_count μ (Finset.univ : Finset (Fin n)).offDiag
      (fun p => A p.1 ∩ A p.2) (fun p _ => (hA p.1).inter (hA p.2)) (α ^ 2)
      (fun p hp => h2 p.1 p.2 (Finset.mem_offDiag.1 hp).2.2) S (k * (k - 1))
      (fun x hx => by
        have hx' : k ≤ (OMA.S_mo_209995.hits A x).card := hx
        refine ⟨(OMA.S_mo_209995.hits A x).offDiag,
          Finset.offDiag_mono (Finset.subset_univ _), ?_, fun p hp => ?_⟩
        · rw [Finset.offDiag_card, ← Nat.mul_sub_one]
          exact Nat.mul_le_mul hx' (Nat.sub_le_sub_right hx' 1)
        · have h := Finset.mem_offDiag.1 hp
          simp [OMA.S_mo_209995.hits] at h
          exact ⟨h.1, h.2.1⟩)
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, ← Nat.mul_sub_one] at key
    exact key
