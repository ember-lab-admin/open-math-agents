import OMAStatements.S_mo_334614
import Mathlib

open Topology Filter

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_334614.main := by
  intro n K _ hK hc hne hS
  refine Set.Subset.antisymm ?_ (closure_minimal interior_subset hK)
  intro x hx
  by_contra hxc
  have hHf : K \ closure (interior K) ⊆ frontier K := fun p hp =>
    ⟨subset_closure hp.1, fun h => hp.2 (subset_closure h)⟩
  obtain ⟨z, hz⟩ := hne
  obtain ⟨q, -, hqI, hqH⟩ := isPreconnected_closed_iff.1 hc.isPreconnected
    (closure (interior K)) (closure (K \ closure (interior K))) isClosed_closure isClosed_closure
    (fun y hy => by
      by_cases h : y ∈ closure (interior K)
      · exact Or.inl h
      · exact Or.inr (subset_closure ⟨hy, h⟩))
    ⟨z, interior_subset hz, subset_closure hz⟩ ⟨x, hx, subset_closure ⟨hx, hxc⟩⟩
  have hqf : q ∈ frontier K := closure_minimal hHf isClosed_frontier hqH
  obtain ⟨φ, k, hqs, himg⟩ := hS q hqf
  by_cases hk : k < n
  swap
  · obtain ⟨p, hps, hpi⟩ := mem_closure_iff.1 hqI φ.source φ.open_source hqs
    have : φ p ∈ φ '' (φ.source ∩ frontier K) := by
      rw [himg]
      exact ⟨φ.map_source hps, fun i hi => absurd i.isLt (by omega)⟩
    obtain ⟨s, hs, hsp⟩ := this
    rw [φ.injOn hs.1 hps hsp] at hs
    exact hs.2.2 hpi
  · let j : Fin n := ⟨k, hk⟩
    obtain ⟨e, he⟩ : ∃ e : EuclideanSpace ℝ (Fin n), e j = 1 :=
      ⟨WithLp.toLp 2 fun _ => 1, rfl⟩
    obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 φ.open_target (φ q) (φ.map_source hqs)
    have hV : IsOpen (φ.source ∩ φ ⁻¹' Metric.ball (φ q) r) :=
      φ.isOpen_inter_preimage Metric.isOpen_ball
    have hqV : q ∈ φ.source ∩ φ ⁻¹' Metric.ball (φ q) r :=
      ⟨hqs, Set.mem_preimage.2 (Metric.mem_ball_self hr)⟩
    have hzero : ∀ y ∈ φ.target, φ.symm y ∈ frontier K → y j = 0 := by
      intro y hy hf
      have : y ∈ φ '' (φ.source ∩ frontier K) := ⟨_, ⟨φ.map_target hy, hf⟩, φ.right_inv hy⟩
      rw [himg] at this
      exact this.2 j le_rfl
    have hU : IsOpen (φ '' (φ.source ∩ φ ⁻¹' Metric.ball (φ q) r ∩ interior K)) :=
      φ.isOpen_image_of_subset_source (hV.inter isOpen_interior) (fun y hy => hy.1.1)
    obtain ⟨p0, hp0V, hp0I⟩ := mem_closure_iff.1 hqI _ hV hqV
    have hex : ∃ a ∈ φ '' (φ.source ∩ φ ⁻¹' Metric.ball (φ q) r ∩ interior K), a j ≠ 0 := by
      have hm : p0 ∈ φ.source ∩ φ ⁻¹' Metric.ball (φ q) r ∩ interior K := ⟨hp0V, hp0I⟩
      have hm' := Set.mem_image_of_mem (⇑φ) hm
      by_cases h : φ p0 j = 0
      · have hg : Continuous fun t : ℝ => φ p0 + t • e := by fun_prop
        have h1 := (hg.tendsto' 0 (φ p0) (by simp)).eventually_mem (hU.mem_nhds hm')
        obtain ⟨t, htU, ht⟩ := ((h1.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))).and
          eventually_mem_nhdsWithin).exists
        have ht' : (0:ℝ) < t := ht
        refine ⟨_, htU, ?_⟩
        simp [h, he, ht'.ne']
      · exact ⟨_, hm', h⟩
    obtain ⟨_, ⟨p1, ⟨hp1V, hp1I⟩, rfl⟩, haj⟩ := hex
    have hlin : IsLinearMap ℝ (fun y : EuclideanSpace ℝ (Fin n) => φ p1 j * y j) := by
      refine ⟨fun u v => ?_, fun m u => ?_⟩
      · show φ p1 j * (u j + v j) = φ p1 j * u j + φ p1 j * v j
        ring
      · show φ p1 j * (m * u j) = m * (φ p1 j * u j)
        ring
    have hC : Convex ℝ (Metric.ball (φ q) r ∩
        {y : EuclideanSpace ℝ (Fin n) | 0 < φ p1 j * y j}) :=
      (convex_ball _ _).inter (convex_halfSpace_gt hlin 0)
    have hsub : φ.symm '' (Metric.ball (φ q) r ∩
        {y : EuclideanSpace ℝ (Fin n) | 0 < φ p1 j * y j}) ⊆ interior K := by
      refine (hC.isPreconnected.image _ (φ.continuousOn_symm.mono
        (fun y hy => hrt hy.1))).subset_left_of_subset_union
        isOpen_interior hK.isOpen_compl (disjoint_compl_right.mono_left interior_subset) ?_ ?_
      · rintro _ ⟨y, hy, rfl⟩
        by_cases hyK : φ.symm y ∈ K
        · left
          by_contra hni
          have h0 := hzero y (hrt hy.1) ⟨subset_closure hyK, hni⟩
          have h2 : 0 < φ p1 j * y j := hy.2
          rw [h0, mul_zero] at h2
          exact lt_irrefl _ h2
        · exact Or.inr hyK
      · have h3 : φ p1 ∈ Metric.ball (φ q) r := Set.mem_preimage.1 hp1V.2
        exact ⟨p1, ⟨φ p1, ⟨h3, mul_self_pos.2 haj⟩, φ.left_inv hp1V.1⟩, hp1I⟩
    obtain ⟨p, hpV, hpH⟩ := mem_closure_iff.1 hqH _ hV hqV
    have hb : φ p j = 0 :=
      hzero _ (φ.map_source hpV.1) (by rw [φ.left_inv hpV.1]; exact hHf hpH)
    refine hpH.2 ?_
    have hg : Continuous fun t : ℝ => φ p + t • (φ p1 j • e) := by fun_prop
    have h0 := hg.tendsto' 0 (φ p) (by simp)
    have h1 : Tendsto (fun t : ℝ => φ.symm (φ p + t • (φ p1 j • e))) (𝓝[>] 0) (𝓝 p) := by
      have := (φ.continuousAt_symm (φ.map_source hpV.1)).tendsto.comp h0
      rw [φ.left_inv hpV.1] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h1 ?_
    have hpB : φ p ∈ Metric.ball (φ q) r := Set.mem_preimage.1 hpV.2
    filter_upwards [(h0.eventually_mem (Metric.isOpen_ball.mem_nhds hpB)).filter_mono
      nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with t htB ht
    refine hsub ⟨_, ⟨htB, ?_⟩, rfl⟩
    have key : (φ p + t • (φ p1 j • e)) j = t * φ p1 j := by simp [hb, he]
    show 0 < φ p1 j * (φ p + t • (φ p1 j • e)) j
    rw [key, mul_left_comm]
    exact mul_pos (show (0:ℝ) < t from ht) (mul_self_pos.2 haj)
