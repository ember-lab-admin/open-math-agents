import OMAStatements.S_mo_205879
import Mathlib

private theorem msm {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] (J K : Ideal A)
    (N : Submodule A M) : (J * K) • N = J • K • N := by
  first
  | exact Submodule.mul_smul
  | exact Submodule.smul_assoc J K N

private theorem key {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
    [Algebra A C] (I : Ideal A) (hI : IsNilpotent I) [Algebra.FormallyEtale A B]
    [Module.Flat A C]
    (ψ : (B ⧸ Ideal.map (algebraMap A B) I) ≃+* (C ⧸ Ideal.map (algebraMap A C) I))
    (hψ : ∀ a : A, ψ (Ideal.Quotient.mk _ (algebraMap A B a)) =
      Ideal.Quotient.mk _ (algebraMap A C a)) :
    Nonempty (B ≃ₐ[A] C) := by
  obtain ⟨n, hn⟩ := hI
  have hn' : I ^ n = ⊥ := hn
  have hJ : IsNilpotent (Ideal.map (algebraMap A C) I) :=
    ⟨n, by rw [← Ideal.map_pow, hn', Ideal.map_bot, Ideal.zero_eq_bot]⟩
  let g : B →ₐ[A] (C ⧸ Ideal.map (algebraMap A C) I) :=
    { ψ.toRingHom.comp (Ideal.Quotient.mk (Ideal.map (algebraMap A B) I)) with
      commutes' := fun a => hψ a }
  have hex : ∃ φ : B →ₐ[A] C,
      (Ideal.Quotient.mkₐ A (Ideal.map (algebraMap A C) I)).comp φ = g :=
    ⟨Algebra.FormallySmooth.lift _ hJ g, Algebra.FormallySmooth.comp_lift _ hJ g⟩
  obtain ⟨φ, hφ⟩ := hex
  have hφ' : ∀ b : B, Ideal.Quotient.mk (Ideal.map (algebraMap A C) I) (φ b)
      = ψ (Ideal.Quotient.mk (Ideal.map (algebraMap A B) I) b) :=
    fun b => DFunLike.congr_fun hφ b
  have hsurj : Function.Surjective φ.toLinearMap := by
    have h1 : (⊤ : Submodule A C) ≤ LinearMap.range φ.toLinearMap ⊔ I • ⊤ := by
      intro c _
      obtain ⟨y, hy⟩ := ψ.surjective (Ideal.Quotient.mk _ c)
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      have h2 : c - φ b ∈ Ideal.map (algebraMap A C) I := by
        rw [← Ideal.Quotient.eq, hφ', hy]
      have h3 : c - φ b ∈ I • (⊤ : Submodule A C) := by
        rw [Ideal.smul_top_eq_map]
        exact h2
      have h4 : φ b ∈ LinearMap.range φ.toLinearMap := ⟨b, rfl⟩
      have h5 := Submodule.add_mem_sup h4 h3
      rwa [add_sub_cancel] at h5
    have h5 : ∀ k : ℕ, (⊤ : Submodule A C) ≤ LinearMap.range φ.toLinearMap ⊔ I ^ k • ⊤ := by
      intro k
      induction k with
      | zero =>
        refine le_sup_of_le_right ?_
        intro x hx
        rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
        exact hx
      | succ k ih =>
        refine ih.trans (sup_le le_sup_left ?_)
        have h6 : I ^ k • (⊤ : Submodule A C)
            ≤ I ^ k • (LinearMap.range φ.toLinearMap ⊔ I • ⊤) :=
          Submodule.smul_mono le_rfl h1
        refine h6.trans ?_
        rw [Submodule.smul_sup, ← msm, ← pow_succ]
        exact sup_le_sup_right Submodule.smul_le_right _
    intro c
    have h6 := h5 n (Submodule.mem_top : c ∈ ⊤)
    rw [hn', Submodule.bot_smul, sup_bot_eq] at h6
    exact h6
  have hker : LinearMap.ker φ.toLinearMap ≤ I • LinearMap.ker φ.toLinearMap := by
    intro x hx
    have hx0 : φ x = 0 := hx
    have h1 : x ∈ Ideal.map (algebraMap A B) I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      apply ψ.injective
      rw [← hφ', hx0]
      simp
    have h2 : x ∈ I • (⊤ : Submodule A B) := by
      rw [Ideal.smul_top_eq_map]
      exact h1
    have h3 : ∃ t : TensorProduct A I B,
        TensorProduct.lid A B (LinearMap.rTensor B I.subtype t) = x := by
      refine Submodule.smul_induction_on (p := fun y => ∃ t : TensorProduct A I B,
        TensorProduct.lid A B (LinearMap.rTensor B I.subtype t) = y) h2 ?_ ?_
      · intro r hr b _
        exact ⟨TensorProduct.tmul A (⟨r, hr⟩ : I) b, by simp⟩
      · rintro y z ⟨s, hs⟩ ⟨t, ht⟩
        exact ⟨s + t, by simp [hs, ht]⟩
    obtain ⟨t, ht⟩ := h3
    have hnat : ∀ u : TensorProduct A I B,
        TensorProduct.lid A C (LinearMap.rTensor C I.subtype
          (LinearMap.lTensor I φ.toLinearMap u))
        = φ (TensorProduct.lid A B (LinearMap.rTensor B I.subtype u)) := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul r b => simp
      | add a b ha hb => simp only [map_add, ha, hb]
    have h4 : LinearMap.lTensor I φ.toLinearMap t = 0 := by
      have hinj : Function.Injective (LinearMap.rTensor C I.subtype) :=
        Module.Flat.rTensor_preserves_injective_linearMap I.subtype Subtype.val_injective
      apply hinj
      apply (TensorProduct.lid A C).injective
      simp only [hnat, ht, hx0, map_zero]
    have h5 := (lTensor_exact I (LinearMap.exact_subtype_ker_map φ.toLinearMap) hsurj t).mp h4
    obtain ⟨s, hs⟩ := h5
    have h6 : ∀ s : TensorProduct A I (LinearMap.ker φ.toLinearMap),
        TensorProduct.lid A B (LinearMap.rTensor B I.subtype
          (LinearMap.lTensor I (LinearMap.ker φ.toLinearMap).subtype s))
        ∈ I • LinearMap.ker φ.toLinearMap := by
      intro s
      induction s using TensorProduct.induction_on with
      | zero =>
        simp only [map_zero]
        exact zero_mem _
      | tmul r k =>
        simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
          Submodule.subtype_apply]
        exact Submodule.smul_mem_smul r.2 k.2
      | add a b ha hb =>
        simp only [map_add]
        exact add_mem ha hb
    rw [← ht, ← hs]
    exact h6 s
  have hpow : ∀ k : ℕ, LinearMap.ker φ.toLinearMap ≤ I ^ k • LinearMap.ker φ.toLinearMap := by
    intro k
    induction k with
    | zero =>
      intro x hx
      rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
      exact hx
    | succ k ih =>
      rw [pow_succ, msm]
      exact ih.trans (Submodule.smul_mono le_rfl hker)
  have hinj : Function.Injective φ.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    have h := hpow n
    rwa [hn', Submodule.bot_smul] at h
  exact ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_205879.main := by
  refine ⟨?_, ?_⟩
  · intro A B C S _ _ _ _ _ _ _ _ _ hE hB hC
    obtain ⟨_, ⟨eB⟩⟩ := hB
    obtain ⟨hflat, ⟨eC⟩⟩ := hC
    have := hE
    have := hflat
    have hm : IsNilpotent (IsLocalRing.maximalIdeal A) := by
      first
      | exact (IsLocalRing.isArtinianRing_iff_isNilpotent_maximalIdeal A).mp inferInstance
      | rw [← IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal A) bot_ne_top]
        exact IsArtinianRing.isNilpotent_jacobson_bot
    exact key (IsLocalRing.maximalIdeal A) hm (eB.trans eC.symm).toRingEquiv
      (fun a => (eB.trans eC.symm).commutes
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) a))
  · intro A B C S _ _ _ _ _ _ I _ p _ _ hI _ _ hE hB hC
    obtain ⟨_, ⟨eB⟩⟩ := hB
    obtain ⟨hflat, ⟨eC⟩⟩ := hC
    have := hE
    have := hflat
    exact key I hI (eB.trans eC.symm).toRingEquiv
      (fun a => (eB.trans eC.symm).commutes (Ideal.Quotient.mk I a))
