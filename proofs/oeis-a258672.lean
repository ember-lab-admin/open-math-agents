import OMAStatements.S_oeis_a258672
import Mathlib

open OMA.S_oeis_a258672 Filter Topology

lemma pl_rec (m k : ℕ) : partsLe m (k+1) =
    partsLe m k + (if k+1 ≤ m then partsLe (m-(k+1)) (k+1) else 0) := by
  have hu : (Finset.univ.filter fun p : Nat.Partition m => ∀ i ∈ p.parts, i ≤ k+1)
      = (Finset.univ.filter fun p : Nat.Partition m => ∀ i ∈ p.parts, i ≤ k) ∪
        (Finset.univ.filter fun p : Nat.Partition m =>
          (∀ i ∈ p.parts, i ≤ k+1) ∧ k+1 ∈ p.parts) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      by_cases hk : k+1 ∈ p.parts
      · exact Or.inr ⟨h, hk⟩
      · refine Or.inl fun i hi => ?_
        have := h i hi
        have : i ≠ k+1 := fun e => hk (e ▸ hi)
        omega
    · rintro (h | h)
      · exact fun i hi => Nat.le_succ_of_le (h i hi)
      · exact h.1
  unfold partsLe
  rw [hu, Finset.card_union_of_disjoint]
  · congr 1
    split_ifs with h
    · refine Finset.card_bij'
        (fun p hp => (⟨p.parts.erase (k+1),
          fun hi => p.parts_pos (Multiset.mem_of_mem_erase hi), by
            have h1 := congrArg Multiset.sum (Multiset.cons_erase (Finset.mem_filter.1 hp).2.2)
            rw [Multiset.sum_cons, p.parts_sum] at h1
            omega⟩ : Nat.Partition (m-(k+1))))
        (fun q _ => (⟨(k+1) ::ₘ q.parts, fun hi => by
            rcases Multiset.mem_cons.1 hi with h2 | h2
            · omega
            · exact q.parts_pos h2, by
            rw [Multiset.sum_cons, q.parts_sum]; omega⟩ : Nat.Partition m)) ?_ ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i hi =>
          (Finset.mem_filter.1 hp).2.1 i (Multiset.mem_of_mem_erase hi)⟩
      · intro q hq
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i hi => ?_, Multiset.mem_cons_self _ _⟩
        rcases Multiset.mem_cons.1 hi with h2 | h2
        · omega
        · exact (Finset.mem_filter.1 hq).2 i h2
      · intro p hp
        exact Nat.Partition.ext (Multiset.cons_erase (Finset.mem_filter.1 hp).2.2)
      · intro q _
        exact Nat.Partition.ext (Multiset.erase_cons_head _ _)
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ hp
      have h1 := Multiset.le_sum_of_mem hp.2
      rw [p.parts_sum] at h1; omega
  · rw [Finset.disjoint_left]
    intro p hp hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    have := hp _ hq.2
    omega

lemma pl_one (m : ℕ) : partsLe m 1 = 1 := by
  unfold partsLe
  refine Finset.card_eq_one.2 ⟨⟨Multiset.replicate m 1, fun h => by
    rw [Multiset.eq_of_mem_replicate h]; exact one_pos, by simp⟩, ?_⟩
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h
    have h1 : p.parts = Multiset.replicate p.parts.card 1 :=
      Multiset.eq_replicate_card.2 fun i hi => le_antisymm (h i hi) (p.parts_pos hi)
    have h2 := congrArg Multiset.sum h1
    rw [p.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one] at h2
    exact Nat.Partition.ext (h1.trans (by rw [← h2]))
  · rintro rfl i hi
    exact (Multiset.eq_of_mem_replicate hi).le

lemma pw1 (x k n : ℕ) : (x+k)^(n+1) ≤ x^(n+1) + (n+1)*k*(x+k)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : x^(n+1) ≤ (x+k)^(n+1) := Nat.pow_le_pow_left (by omega) _
    calc (x+k)^(n+1+1) = (x+k)^(n+1) * (x+k) := pow_succ _ _
      _ ≤ (x^(n+1) + (n+1)*k*(x+k)^n) * (x+k) := Nat.mul_le_mul ih le_rfl
      _ = x^(n+2) + k*x^(n+1) + (n+1)*k*(x+k)^(n+1) := by ring
      _ ≤ x^(n+2) + k*(x+k)^(n+1) + (n+1)*k*(x+k)^(n+1) :=
        Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul le_rfl h)) le_rfl
      _ = x^(n+1+1) + (n+1+1)*k*(x+k)^(n+1) := by ring

lemma pw2 (x k n : ℕ) : x^(n+1) + (n+1)*k*x^n ≤ (x+k)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc x^(n+1+1) + (n+1+1)*k*x^(n+1)
        ≤ x^(n+1+1) + (n+1+1)*k*x^(n+1) + (n+1)*k^2*x^n := Nat.le_add_right _ _
      _ = (x^(n+1) + (n+1)*k*x^n) * (x+k) := by ring
      _ ≤ (x+k)^(n+1) * (x+k) := Nat.mul_le_mul ih le_rfl
      _ = (x+k)^(n+1+1) := (pow_succ _ _).symm

lemma fac2 (d : ℕ) : (d+1+1).factorial * (d+1).factorial
    = (d+2)*(d+1) * ((d+1).factorial * d.factorial) := by
  rw [Nat.factorial_succ (d+1), Nat.factorial_succ d]; ring

lemma low (d m : ℕ) : m^d ≤ partsLe m (d+1) * ((d+1).factorial * d.factorial) := by
  induction d generalizing m with
  | zero => simp [pl_one]
  | succ d ihd =>
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
      have h2 : (d+2)*(d+1)*m^d ≤ partsLe m (d+1) * ((d+1+1).factorial * (d+1).factorial) := by
        rw [fac2, mul_left_comm]; exact Nat.mul_le_mul le_rfl (ihd m)
      rw [pl_rec m (d+1), add_mul]
      split_ifs with h
      · obtain ⟨r, rfl⟩ : ∃ r, m = r + (d+2) := ⟨m - (d+2), by omega⟩
        rw [show r + (d+2) - (d+1+1) = r by omega]
        calc (r+(d+2))^(d+1) ≤ r^(d+1) + (d+1)*(d+2)*(r+(d+2))^d := pw1 _ _ _
          _ = (d+2)*(d+1)*(r+(d+2))^d + r^(d+1) := by ring
          _ ≤ _ := Nat.add_le_add h2 (ihm r (by omega))
      · rw [zero_mul, add_zero, pow_succ']
        exact le_trans (Nat.mul_le_mul (by nlinarith) le_rfl) h2

lemma up (d m : ℕ) : partsLe m (d+1) * ((d+1).factorial * d.factorial) ≤ (m + (d+1)^2)^d := by
  induction d generalizing m with
  | zero => simp [pl_one]
  | succ d ihd =>
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
      have h2 : partsLe m (d+1) * ((d+1+1).factorial * (d+1).factorial)
          ≤ (d+2)*(d+1)*(m+(d+1)^2)^d := by
        rw [fac2, mul_left_comm]; exact Nat.mul_le_mul le_rfl (ihd m)
      rw [pl_rec m (d+1), add_mul]
      split_ifs with h
      · obtain ⟨r, rfl⟩ : ∃ r, m = r + (d+2) := ⟨m - (d+2), by omega⟩
        rw [show r + (d+2) - (d+1+1) = r by omega]
        have h5 : (r+(d+2)+(d+1)^2)^d ≤ (r+(d+1+1)^2)^d := Nat.pow_le_pow_left (by nlinarith) _
        calc _ ≤ (d+2)*(d+1)*(r+(d+1+1)^2)^d + (r+(d+1+1)^2)^(d+1) :=
              Nat.add_le_add (h2.trans (Nat.mul_le_mul le_rfl h5)) (ihm r (by omega))
          _ = (r+(d+1+1)^2)^(d+1) + (d+1)*(d+2)*(r+(d+1+1)^2)^d := by ring
          _ ≤ (r+(d+1+1)^2+(d+2))^(d+1) := pw2 _ _ _
          _ = (r+(d+2)+(d+1+1)^2)^(d+1) := by ring
      · rw [zero_mul, add_zero, pow_succ' _ d]
        exact h2.trans (Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left (by nlinarith) _))

theorem OMA.solution : type_of% @OMA.S_oeis_a258672.main := by
  have hlim : Tendsto (fun n : ℕ => Real.exp ((n:ℝ)^2 / 2^n)) atTop (𝓝 1) := by
    have := (Real.continuous_exp.tendsto 0).comp
      (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ) < 2))
    rw [Real.exp_zero] at this
    exact this
  have hev : ∀ n : ℕ, 1 ≤ n →
      1 ≤ (a n : ℝ) / (((n : ℝ) ^ n * (2 : ℝ) ^ (n * (n - 1))) / (n.factorial : ℝ) ^ 2) ∧
      (a n : ℝ) / (((n : ℝ) ^ n * (2 : ℝ) ^ (n * (n - 1))) / (n.factorial : ℝ) ^ 2)
        ≤ Real.exp ((n:ℝ)^2 / 2^n) := by
    intro n hn
    obtain ⟨d, rfl⟩ : ∃ d, n = d+1 := ⟨n-1, by omega⟩
    have key : ((d+1 : ℕ):ℝ)^(d+1) * 2^((d+1)*(d+1-1)) / ((d+1).factorial:ℝ)^2
        = (((d+1)*2^(d+1) : ℕ):ℝ)^d / (((d+1).factorial * d.factorial : ℕ):ℝ) := by
      rw [Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast
      rw [mul_pow ((d:ℝ)+1) (2^(d+1)), ← pow_mul (2:ℝ), pow_succ ((d:ℝ)+1) d,
        div_eq_div_iff (by positivity) (by positivity)]
      ring
    obtain ⟨M, hM⟩ : ∃ M, M = (d+1)*2^(d+1) := ⟨_, rfl⟩
    have ha : a (d+1) = partsLe M (d+1) := by rw [hM]; exact if_neg (Nat.succ_ne_zero d)
    have hm : (0:ℝ) < (M:ℝ) := Nat.cast_pos.2 (by rw [hM]; positivity)
    have l' : (M:ℝ)^d ≤ (partsLe M (d+1) : ℝ) * (((d+1).factorial * d.factorial : ℕ):ℝ) := by
      exact_mod_cast low d M
    have u' : (partsLe M (d+1) : ℝ) * (((d+1).factorial * d.factorial : ℕ):ℝ)
        ≤ ((M:ℝ) + ((d:ℝ)+1)^2)^d := by exact_mod_cast up d M
    rw [ha, key, ← hM, div_div_eq_mul_div]
    refine ⟨(one_le_div (pow_pos hm d)).2 l', ?_⟩
    rw [div_le_iff₀ (pow_pos hm d)]
    refine u'.trans ?_
    have e : (M:ℝ) + ((d:ℝ)+1)^2 = (1 + ((d:ℝ)+1)/2^(d+1)) * (M:ℝ) := by
      have h : ((d:ℝ)+1)/2^(d+1) * (M:ℝ) = ((d:ℝ)+1)^2 := by
        rw [hM]; push_cast
        rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]; ring
      linear_combination (-1:ℝ) * h
    rw [e, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hm.le d)
    have f : (d:ℝ) * (((d:ℝ)+1)/2^(d+1)) ≤ ((d+1 : ℕ):ℝ)^2 / 2^(d+1) := by
      push_cast
      rw [← mul_div_assoc]
      gcongr
      nlinarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
    refine le_trans ?_ (Real.exp_le_exp.2 f)
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity)
      (by linarith [Real.add_one_le_exp (((d:ℝ)+1)/2^(d+1))]) d
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).2 ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0:ℝ) < n := Nat.cast_pos.2 hn
    exact ne_of_gt (div_pos (mul_pos (pow_pos this _) (pow_pos two_pos _))
      (pow_pos (Nat.cast_pos.2 n.factorial_pos) _))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn using (hev n hn).1
    · filter_upwards [eventually_ge_atTop 1] with n hn using (hev n hn).2
