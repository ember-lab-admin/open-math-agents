import OMAStatements.S_mo_181754
import Mathlib

private theorem sub_inj {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
    {σ : Representation k G V} (a b : Subrepresentation σ)
    (h : a.toSubmodule = b.toSubmodule) : a = b := by
  obtain ⟨a, _⟩ := a
  obtain ⟨b, _⟩ := b
  obtain rfl : a = b := h
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_181754.main := by
  intro k _ G _ N hN V _ _ _ ρ h
  classical
  have hm : ∀ (a b : G) (X : Submodule k V), (X.map (ρ b)).map (ρ a) = X.map (ρ (a * b)) := by
    intro a b X
    rw [← Submodule.map_comp, map_mul] <;> rfl
  have h1 : ∀ X : Submodule k V, X.map (ρ 1) = X := fun X => by
    rw [map_one]
    exact Submodule.map_id X
  have hl : ∀ (g : G) (X : Submodule k V), (X.map (ρ g)).map (ρ g⁻¹) = X := fun g X => by
    rw [hm, inv_mul_cancel, h1]
  have hr : ∀ (g : G) (X : Submodule k V), (X.map (ρ g⁻¹)).map (ρ g) = X := fun g X => by
    rw [hm, mul_inv_cancel, h1]
  have hS : ∀ (g : G) (X : Submodule k V), (∀ n : N, ∀ v ∈ X, ρ n v ∈ X) →
      ∀ n : N, ∀ v ∈ X.map (ρ g), ρ n v ∈ X.map (ρ g) := by
    rintro g X hX n _ ⟨x, hx, rfl⟩
    have hc : g⁻¹ * (n : G) * g ∈ N := by simpa using hN.conj_mem n n.2 g⁻¹
    refine ⟨_, hX ⟨_, hc⟩ x hx, ?_⟩
    change (ρ g * ρ (g⁻¹ * (n : G) * g)) x = (ρ (n : G) * ρ g) x
    rw [← map_mul, ← map_mul, show g * (g⁻¹ * (n : G) * g) = (n : G) * g by group]
  have htop : (⊤ : Submodule k V) ≠ ⊥ := by
    intro e
    have : ∀ X : Submodule k V, X = ⊥ := fun X => le_bot_iff.1 (le_top.trans_eq e)
    obtain ⟨a, b, hab⟩ := h.exists_pair_ne
    exact hab (sub_inj a b ((this _).trans (this _).symm))
  obtain ⟨M, ⟨hM0, hMS⟩, hMmin⟩ := (wellFounded_lt (α := Submodule k V)).has_min
    {X : Submodule k V | X ≠ ⊥ ∧ ∀ n : N, ∀ v ∈ X, ρ n v ∈ X}
    ⟨⊤, htop, fun _ _ _ => Submodule.mem_top⟩
  let T : G → Submodule k V := fun g => M.map (ρ g)
  have hmin : ∀ (g : G) (X : Submodule k V), X ≤ T g → (∀ n : N, ∀ v ∈ X, ρ n v ∈ X) →
      X ≠ ⊥ → X = T g := by
    intro g X hX hXS hX0
    have hle : X.map (ρ g⁻¹) ≤ M := (Submodule.map_mono hX).trans_eq (hl g M)
    have heq : X.map (ρ g⁻¹) = M := by
      refine (lt_or_eq_of_le hle).resolve_left
        (hMmin (X.map (ρ g⁻¹)) ⟨fun e => hX0 ?_, hS g⁻¹ X hXS⟩)
      rw [← hr g X, e, Submodule.map_bot]
    change X = M.map (ρ g)
    rw [← heq, hr]
  have hT0 : ∀ g, T g ≠ ⊥ := fun g e => hM0 (by
    rw [← hl g M, show M.map (ρ g) = ⊥ from e, Submodule.map_bot])
  have hsup : ⨆ g, T g = ⊤ := by
    have hG : ∀ a, (⨆ g, T g).map (ρ a) ≤ ⨆ g, T g := fun a => by
      rw [Submodule.map_iSup]
      exact iSup_le fun g => (hm a g M).trans_le (le_iSup T (a * g))
    rcases h.eq_bot_or_eq_top (⟨⨆ g, T g, fun a v hv => hG a (Submodule.mem_map_of_mem hv)⟩ :
      Subrepresentation ρ) with e | e
    · have e' : (⨆ g, T g) = ⊥ := congrArg Subrepresentation.toSubmodule e
      exact absurd (le_bot_iff.1 ((le_iSup T 1).trans_eq e')) (hT0 1)
    · exact congrArg Subrepresentation.toSubmodule e
  have hfin : ∃ s : Finset G, s.sup T = ⊤ := by
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := (wellFounded_gt (α := Submodule k V)).has_min
      (Set.range fun s : Finset G => s.sup T) ⟨_, ∅, rfl⟩
    refine ⟨s, top_le_iff.1 (hsup.symm.trans_le (iSup_le fun g => ?_))⟩
    have hle : s.sup T ≤ (insert g s).sup T := Finset.sup_mono (Finset.subset_insert g s)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact absurd hlt (hs _ (Set.mem_range_self (insert g s)))
    · rw [heq]
      exact Finset.le_sup (Finset.mem_insert_self g s)
  obtain ⟨s, hs, hsmin⟩ := (InvImage.wf (Finset.card (α := G)) wellFounded_lt).has_min
    {s : Finset G | s.sup T = ⊤} hfin
  have hs' : s.sup T = ⊤ := hs
  have hR : ∀ (t : Finset G) (n : N), ∀ v ∈ t.sup T, ρ n v ∈ t.sup T := fun t n =>
    show t.sup T ≤ (t.sup T).comap (ρ n) from
      Finset.sup_le fun g hg v hv => Finset.le_sup (f := T) hg (hS g M hMS n v hv)
  obtain ⟨e⟩ : Nonempty (Fin s.card ≃ s) := ⟨s.equivFin.symm⟩
  refine ⟨s.card, fun i => ⟨T (e i), fun n v hv => hS (e i) M hMS n v hv⟩, ?_,
    fun i => ?_, fun i j => ?_⟩
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    change iSupIndep (fun i => T (e i)) ∧ ⨆ i, T (e i) = ⊤
    refine ⟨fun i => ?_, ?_⟩
    · have hd : Disjoint (T (e i)) ((s.erase (e i)).sup T) := by
        by_contra hc
        have heq : T (e i) ⊓ (s.erase (e i)).sup T = T (e i) :=
          hmin _ _ inf_le_left (fun n v hv => ⟨hS _ M hMS n v hv.1, hR _ n v hv.2⟩)
            (fun c => hc (disjoint_iff.2 c))
        have hi : T (e i) ≤ (s.erase (e i)).sup T := inf_eq_left.1 heq
        refine hsmin (s.erase (e i)) ?_ (Finset.card_erase_lt_of_mem (e i).2)
        show (s.erase (e i)).sup T = ⊤
        refine top_le_iff.1 (hs'.symm.trans_le (Finset.sup_le fun g hg => ?_))
        by_cases c : g = e i
        · rw [c]
          exact hi
        · exact Finset.le_sup (Finset.mem_erase.2 ⟨c, hg⟩)
      exact hd.mono_right (iSup₂_le fun j hj => Finset.le_sup
        (Finset.mem_erase.2 ⟨fun c => hj (e.injective (Subtype.ext c)), (e j).2⟩))
    · refine top_le_iff.1 (hs'.symm.trans_le (Finset.sup_le fun g hg => ?_))
      have := le_iSup (fun i => T (e i)) (e.symm ⟨g, hg⟩)
      simpa only [Equiv.apply_symm_apply] using this
  · refine { exists_pair_ne := ⟨⊥, ⊤, fun c => ?_⟩, eq_bot_or_eq_top := fun X => ?_ }
    · have := Submodule.nontrivial_iff_ne_bot.2 (hT0 (e i))
      have c' : (⊥ : Submodule k (T (e i))) = ⊤ := congrArg Subrepresentation.toSubmodule c
      exact bot_ne_top c'
    · have hY := hmin (e i) (X.toSubmodule.map (T (e i)).subtype)
        (by rintro _ ⟨x, -, rfl⟩; exact x.2)
        (by rintro n _ ⟨x, hx, rfl⟩; exact ⟨_, X.apply_mem_toSubmodule n hx, rfl⟩)
      by_cases c : X.toSubmodule.map (T (e i)).subtype = ⊥
      · left
        exact sub_inj _ _ (Submodule.map_injective_of_injective (f := (T (e i)).subtype)
          (fun _ _ q => Subtype.ext q) (c.trans (Submodule.map_bot _).symm))
      · right
        exact sub_inj _ _ (Submodule.map_injective_of_injective (f := (T (e i)).subtype)
          (fun _ _ q => Subtype.ext q) ((hY c).trans (Submodule.map_subtype_top _).symm))
  · have hd : ∀ g, Module.finrank k (T g) = Module.finrank k M := fun g =>
      le_antisymm (Submodule.finrank_map_le (ρ g) M)
        ((congrArg (fun X : Submodule k V => Module.finrank k X) (hl g M)).symm.trans_le
          (Submodule.finrank_map_le (ρ g⁻¹) (T g)))
    exact (hd (e i)).trans (hd (e j)).symm
