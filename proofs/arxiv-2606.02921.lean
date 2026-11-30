import OMAStatements.S_arxiv_2606_02921
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_02921.main := by
  intro V _ _ _ B hA hN K
  have hR : B.IsRefl := hA.isRefl
  constructor
  · intro hK
    let T : Set (Submodule ℂ V) := {S | B.orthogonal K ≤ S ∧ S ≤ K ∧ S ≤ B.orthogonal S}
    have h0 : B.orthogonal K ∈ T :=
      ⟨le_rfl, hK, fun x hx n hn => hx n (hK hn)⟩
    obtain ⟨S, ⟨h1, h2, h3⟩, hmax⟩ := wellFounded_gt.has_min T ⟨_, h0⟩
    refine ⟨S, h2, le_antisymm h3 fun x hx => ?_⟩
    have hxK : x ∈ K := by
      rw [← LinearMap.BilinForm.orthogonal_orthogonal hN hR K]
      exact LinearMap.BilinForm.orthogonal_le h1 hx
    have hmem : S ⊔ Submodule.span ℂ {x} ∈ T := by
      refine ⟨h1.trans le_sup_left,
        sup_le h2 ((Submodule.span_singleton_le_iff_mem _ _).2 hxK), ?_⟩
      intro y hy z hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
      obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1 hz
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hb
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hd
      have e1 : B c a = 0 := h3 ha c hc
      have e2 : B c x = 0 := hx c hc
      have e3 : B x a = 0 := hR _ _ (hx a ha)
      have e4 : B x x = 0 := hA x
      show B (c + t • x) (a + s • x) = 0
      simp [e1, e2, e3, e4]
    have hle : S ≤ S ⊔ Submodule.span ℂ {x} := le_sup_left
    have heq : S = S ⊔ Submodule.span ℂ {x} :=
      (lt_or_eq_of_le hle).resolve_left (hmax _ hmem)
    rw [heq]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
  · rintro ⟨S, h1, h2⟩
    have h : B.orthogonal K ≤ B.orthogonal S := LinearMap.BilinForm.orthogonal_le h1
    exact (h.trans h2.ge).trans h1
