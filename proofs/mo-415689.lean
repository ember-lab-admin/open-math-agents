import OMAStatements.S_mo_415689
import Mathlib

open MeasureTheory
open scoped ENNReal

namespace OMA.P_mo_415689

open OMA.S_mo_415689

instance : IsProbabilityMeasure unitMeasure := ⟨by simp⟩

lemma hmp : MeasurePreserving (fun x : ℝ => 1 - x) unitMeasure unitMeasure := by
  have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).restrict_preimage
    (measurableSet_Icc (a := (0:ℝ)) (b := 1))
  have e : (fun x : ℝ => 1 - x) ⁻¹' Set.Icc (0:ℝ) 1 = Set.Icc (0:ℝ) 1 := by
    rw [Set.preimage_const_sub_Icc]
    norm_num
  rw [e] at h
  exact h

lemma integ (f : L2Unit) : Integrable (f : ℝ → ℂ) unitMeasure :=
  (Lp.memLp f).integrable one_le_two

lemma congrI {g h : ℝ → ℂ} (e : g =ᵐ[unitMeasure] h) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∫ t in (0:ℝ)..x, g t = ∫ t in (0:ℝ)..x, h t := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 e] with t ht htx
  rw [Set.uIoc_of_le hx.1] at htx
  exact ht ⟨htx.1.le, htx.2.trans hx.2⟩

lemma ii {g : ℝ → ℂ} (hg : Integrable g unitMeasure) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    IntervalIntegrable g volume 0 x :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).2
    (IntegrableOn.mono_set hg (Set.Icc_subset_Icc_right hx.2))

lemma bnd (f : L2Unit) :
    ∀ᵐ x ∂unitMeasure, ‖∫ t in (0:ℝ)..x, (f : ℝ → ℂ) t‖ ≤ ‖f‖ := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have h1 : ‖∫ t in (0:ℝ)..x, (f : ℝ → ℂ) t‖ ≤ ∫ t, ‖(f : ℝ → ℂ) t‖ ∂unitMeasure := by
    rw [intervalIntegral.integral_of_le hx.1]
    refine (norm_integral_le_integral_norm _).trans ?_
    exact setIntegral_mono_set (integ f).norm
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hx.2)).eventuallyLE
  refine h1.trans ?_
  rw [integral_norm_eq_lintegral_enorm (integ f).1, ← eLpNorm_one_eq_lintegral_enorm,
    Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_le_eLpNorm_of_exponent_le one_le_two (Lp.aestronglyMeasurable f))

lemma memF (f : L2Unit) :
    MemLp (fun x => ∫ t in (0:ℝ)..x, (f : ℝ → ℂ) t) 2 unitMeasure := by
  refine MemLp.of_bound ?_ ‖f‖ (bnd f)
  have h01 : (0:ℝ) ≤ 1 := zero_le_one
  have : ContinuousOn (fun x => ∫ t in (0:ℝ)..x, (f : ℝ → ℂ) t) (Set.uIcc (0:ℝ) 1) :=
    intervalIntegral.continuousOn_primitive_interval
      (by rw [Set.uIcc_of_le h01]; exact integ f)
  rw [Set.uIcc_of_le h01] at this
  exact this.aestronglyMeasurable measurableSet_Icc

lemma exV : ∃ V : L2Unit →L[ℂ] L2Unit, IsVolterra V := by
  let L : L2Unit →ₗ[ℂ] L2Unit :=
    { toFun := fun f => (memF f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        simp only [Pi.add_apply]
        rw [congrI (Lp.coeFn_add f g) hx]
        exact intervalIntegral.integral_add (ii (integ f) hx) (ii (integ g) hx)
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        simp only [Pi.smul_apply]
        rw [congrI (Lp.coeFn_smul c f) hx]
        exact intervalIntegral.integral_smul c _ }
  refine ⟨L.mkContinuous ((measureUnivNNReal unitMeasure : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹)
    (fun f => ?_), fun f => (memF f).coeFn_toLp⟩
  apply Lp.norm_le_of_ae_bound (norm_nonneg f)
  filter_upwards [(memF f).coeFn_toLp, bnd f] with x h1 h2
  change ‖((memF f).toLp _ : ℝ → ℂ) x‖ ≤ ‖f‖
  rw [h1]
  exact h2

noncomputable def J : L2Unit →L[ℂ] L2Unit :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ => 1 - x) hmp).toContinuousLinearMap

lemma hJ (f : L2Unit) :
    (J f : ℝ → ℂ) =ᵐ[unitMeasure] (f : ℝ → ℂ) ∘ (fun x : ℝ => 1 - x) :=
  Lp.coeFn_compMeasurePreserving f hmp

lemma JJ (f : L2Unit) : J (J f) = f := by
  apply Lp.ext
  filter_upwards [hJ (J f), hmp.quasiMeasurePreserving.tendsto_ae.eventually (hJ f)]
    with x h1 h2
  rw [h1, Function.comp_apply]
  refine h2.trans ?_
  simp

noncomputable def K (f g : ℝ → ℂ) (x t : ℝ) : ℂ :=
  Set.indicator {p : ℝ × ℝ | p.1 < p.2} (fun p => g p.1 * (starRingEnd ℂ) (f p.2)) (x, t)

lemma adj (V : L2Unit →L[ℂ] L2Unit) (hV : IsVolterra V) :
    V.adjoint = J.comp (V.comp J) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro f g
  have hf' : Integrable (fun t => (starRingEnd ℂ) ((f : ℝ → ℂ) t)) unitMeasure :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp (integ f)
  have hK : Integrable (Function.uncurry (K f g)) (unitMeasure.prod unitMeasure) :=
    ((integ g).mul_prod hf').indicator (measurableSet_lt measurable_fst measurable_snd)
  have hl : ∀ᵐ x ∂unitMeasure,
      inner ℂ ((J (V (J f)) : ℝ → ℂ) x) ((g : ℝ → ℂ) x)
        = ∫ t, K f g x t ∂unitMeasure := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hJ (V (J f)),
      hmp.quasiMeasurePreserving.tendsto_ae.eventually (hV (J f))] with x hx h1 h2
    have h3 : (J (V (J f)) : ℝ → ℂ) x = ∫ t in x..(1:ℝ), (f : ℝ → ℂ) t := by
      rw [h1]
      simp only [Function.comp_apply]
      refine h2.trans ?_
      have hx' : 1 - x ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [congrI (hJ f) hx']
      simp only [Function.comp_apply]
      rw [intervalIntegral.integral_comp_sub_left (fun t => (f : ℝ → ℂ) t)]
      simp
    have e : (fun t => K f g x t) = fun t => (g : ℝ → ℂ) x *
        (Set.Ioi x).indicator (fun t => (starRingEnd ℂ) ((f : ℝ → ℂ) t)) t := by
      funext t
      unfold K
      by_cases h : x < t <;> simp [Set.indicator_apply, h]
    have s : Set.Ioi x ∩ Set.Icc (0:ℝ) 1 = Set.Ioc x 1 := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
      constructor
      · rintro ⟨a, -, b⟩
        exact ⟨a, b⟩
      · rintro ⟨a, b⟩
        exact ⟨a, by linarith [hx.1], b⟩
    rw [h3, RCLike.inner_apply, e, integral_const_mul, integral_indicator measurableSet_Ioi,
      integral_conj, Measure.restrict_restrict measurableSet_Ioi, s,
      intervalIntegral.integral_of_le hx.2]
  have hr : ∀ᵐ t ∂unitMeasure,
      inner ℂ ((f : ℝ → ℂ) t) ((V g : ℝ → ℂ) t) = ∫ x, K f g x t ∂unitMeasure := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hV g] with t ht h1
    have h2 : (V g : ℝ → ℂ) t = ∫ x in (0:ℝ)..t, (g : ℝ → ℂ) x := h1
    have e : (fun x => K f g x t) = fun x =>
        (Set.Iio t).indicator (g : ℝ → ℂ) x * (starRingEnd ℂ) ((f : ℝ → ℂ) t) := by
      funext x
      unfold K
      by_cases h : x < t <;> simp [Set.indicator_apply, h]
    have s : Set.Iio t ∩ Set.Icc (0:ℝ) 1 = Set.Ico 0 t := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
      constructor
      · rintro ⟨a, b, -⟩
        exact ⟨b, a⟩
      · rintro ⟨a, b⟩
        exact ⟨b, a, by linarith [ht.2]⟩
    rw [RCLike.inner_apply, h2, e, integral_mul_const, integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, s, intervalIntegral.integral_of_le ht.1,
      integral_Ico_eq_integral_Ioc]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, L2.inner_def,
    L2.inner_def, integral_congr_ae hl, integral_congr_ae hr]
  exact integral_integral_swap hK

end OMA.P_mo_415689

open MeasureTheory OMA.S_mo_415689 OMA.P_mo_415689 in
theorem OMA.solution : type_of% @OMA.S_mo_415689.main := by
  refine ⟨exV, fun V hV => ⟨V.comp J, ?_, ?_⟩⟩
  · intro h0
    have m : MemLp (fun _ : ℝ => (1:ℂ)) 2 unitMeasure := memLp_const 1
    obtain ⟨one, hc⟩ : ∃ one : L2Unit, (one : ℝ → ℂ) =ᵐ[unitMeasure] fun _ => (1:ℂ) :=
      ⟨m.toLp _, m.coeFn_toLp⟩
    have h1 : V one = 0 := by
      have := congrArg (fun A : L2Unit →L[ℂ] L2Unit => A (J one)) h0
      simpa [JJ] using this
    have h2 : ∀ᵐ x ∂unitMeasure, False := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hV one,
        Lp.coeFn_zero ℂ 2 unitMeasure, Measure.ae_ne unitMeasure 0] with x hx h2 h3 h5
      have h6 : (V one : ℝ → ℂ) x = ∫ t in (0:ℝ)..x, (one : ℝ → ℂ) t := h2
      rw [h1, h3, congrI hc hx, intervalIntegral.integral_const, sub_zero, Pi.zero_apply,
        Complex.real_smul, mul_one] at h6
      exact h5 (Complex.ofReal_eq_zero.1 h6.symm)
    exact h2.exists.elim fun _ h => h
  · rw [adj V hV]
    ext1 f
    simp only [ContinuousLinearMap.comp_apply, JJ]
