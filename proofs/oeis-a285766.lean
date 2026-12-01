import OMAStatements.S_oeis_a285766
import Mathlib

open OMA.S_oeis_a285766

lemma mem_bk (n : ℕ) (W : Finset Cell) (p : Cell) :
    p ∈ banks n W ↔ (p ∈ board n ∧ p ∉ W) ∧ ∃ w ∈ W, Rook w p := by
  classical
  simp only [banks, Finset.mem_filter, Finset.mem_sdiff]

lemma mem_bd (n : ℕ) (p : Cell) :
    p ∈ board n ↔ (0 ≤ p.1 ∧ p.1 ≤ (n:ℤ)) ∧ (0 ≤ p.2 ∧ p.2 ≤ (n:ℤ)) := by
  simp only [board, square, Finset.mem_product, Finset.mem_Icc]

lemma mem_ell (n : ℕ) (x y a b : ℤ) :
    ((a, b) : Cell) ∈ Finset.Icc (1:ℤ) ((n:ℤ)-1) ×ˢ {y} ∪ {x} ×ˢ Finset.Icc (1:ℤ) ((n:ℤ)-1) ↔
    (1 ≤ a ∧ a ≤ (n:ℤ)-1 ∧ b = y) ∨ (a = x ∧ 1 ≤ b ∧ b ≤ (n:ℤ)-1) := by
  simp only [Finset.mem_union, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton, and_assoc]

set_option maxHeartbeats 1000000 in
lemma many_banks (n : ℕ) (hn : 2 < n) (x y : ℤ) (hx : x = 1 ∨ x = (n:ℤ)-1)
    (hy : y = 1 ∨ y = (n:ℤ)-1) :
    4*n-5 ≤ (banks n (Finset.Icc (1:ℤ) ((n:ℤ)-1) ×ˢ {y} ∪
      {x} ×ˢ Finset.Icc (1:ℤ) ((n:ℤ)-1))).card := by
  obtain ⟨g, hg⟩ : ∃ g : ℤ → Cell, ∀ k, g k =
      if k < (n:ℤ)-1 then (k+1, 0) else if k < 2*(n:ℤ)-2 then (0, k-n+2)
      else if k < 3*(n:ℤ)-4 then (k-2*n+4, 2) else if k < 4*(n:ℤ)-7 then (2, k-3*n+7)
      else if k = 4*(n:ℤ)-7 then ((n:ℤ), 1) else (1, (n:ℤ)) := ⟨_, fun _ => rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℤ → ℤ → ℤ, ∀ a t, r a t = if a = 1 then t else (n:ℤ) - t :=
    ⟨_, fun _ _ => rfl⟩
  have rinj : ∀ z t u, r z t = r z u → t = u := by
    intro z t u h
    simp only [hr] at h
    split_ifs at h <;> omega
  have rbd : ∀ z t : ℤ, 0 ≤ t → t ≤ (n:ℤ) → 0 ≤ r z t ∧ r z t ≤ (n:ℤ) := by
    intro z t h1 h2
    simp only [hr]
    split_ifs <;> omega
  have rng : ∀ z t : ℤ, (1 ≤ r z t ∧ r z t ≤ (n:ℤ)-1) ↔ (1 ≤ t ∧ t ≤ (n:ℤ)-1) := by
    intro z t
    simp only [hr]
    split_ifs <;> constructor <;> intro h <;> omega
  have eqz : ∀ z : ℤ, (z = 1 ∨ z = (n:ℤ)-1) → ∀ t : ℤ, (r z t = z ↔ t = 1) := by
    intro z hz t
    simp only [hr]
    split_ifs <;> constructor <;> intro h <;> omega
  have adj : ∀ z t u : ℤ, (t+1 = u ∨ u+1 = t) →
      (r z t + 1 = r z u ∨ r z u + 1 = r z t) := by
    intro z t u h
    simp only [hr]
    split_ifs <;> omega
  have A : ∀ a b : ℤ, ((r x a, r y b) : Cell) ∈ Finset.Icc (1:ℤ) ((n:ℤ)-1) ×ˢ {y} ∪
      {x} ×ˢ Finset.Icc (1:ℤ) ((n:ℤ)-1) ↔
      (1 ≤ a ∧ a ≤ (n:ℤ)-1 ∧ b = 1) ∨ (a = 1 ∧ 1 ≤ b ∧ b ≤ (n:ℤ)-1) := by
    intro a b
    rw [mem_ell]
    refine or_congr ?_ (and_congr (eqz x hx a) (rng y b))
    simp only [← and_assoc]
    exact and_congr (rng x a) (eqz y hy b)
  have mv : ∀ a b c d : ℤ, (0 ≤ a ∧ a ≤ (n:ℤ) ∧ 0 ≤ b ∧ b ≤ (n:ℤ)) →
      ¬ ((1 ≤ a ∧ a ≤ (n:ℤ)-1 ∧ b = 1) ∨ (a = 1 ∧ 1 ≤ b ∧ b ≤ (n:ℤ)-1)) →
      ((1 ≤ c ∧ c ≤ (n:ℤ)-1 ∧ d = 1) ∨ (c = 1 ∧ 1 ≤ d ∧ d ≤ (n:ℤ)-1)) →
      Rook (c, d) (a, b) →
      (r x a, r y b) ∈ banks n (Finset.Icc (1:ℤ) ((n:ℤ)-1) ×ˢ {y} ∪
        {x} ×ˢ Finset.Icc (1:ℤ) ((n:ℤ)-1)) := by
    intro a b c d h1 h2 h3 h4
    rw [mem_bk, mem_bd]
    refine ⟨⟨⟨rbd x a h1.1 h1.2.1, rbd y b h1.2.2.1 h1.2.2.2⟩, fun h => h2 ((A a b).mp h)⟩,
      (r x c, r y d), (A c d).mpr h3, ?_⟩
    unfold Rook at h4 ⊢
    dsimp only at h4 ⊢
    rcases h4 with ⟨e, h⟩ | ⟨e, h⟩
    · exact Or.inl ⟨by rw [e], adj y _ _ h⟩
    · exact Or.inr ⟨by rw [e], adj x _ _ h⟩
  clear hx hy
  have M : ∀ k : ℤ, 0 ≤ k → k ≤ 4*(n:ℤ)-6 →
      (r x (g k).1, r y (g k).2) ∈ banks n (Finset.Icc (1:ℤ) ((n:ℤ)-1) ×ˢ {y} ∪
        {x} ×ˢ Finset.Icc (1:ℤ) ((n:ℤ)-1)) := by
    intro k k0 k1
    rw [hg]
    split_ifs
    · exact mv (k+1) 0 (k+1) 1 (by omega) (by omega) (by omega)
        (by unfold Rook; dsimp only; omega)
    · exact mv 0 (k-n+2) 1 (k-n+2) (by omega) (by omega) (by omega)
        (by unfold Rook; dsimp only; omega)
    · exact mv (k-2*n+4) 2 (k-2*n+4) 1 (by omega) (by omega) (by omega)
        (by unfold Rook; dsimp only; omega)
    · exact mv 2 (k-3*n+7) 1 (k-3*n+7) (by omega) (by omega) (by omega)
        (by unfold Rook; dsimp only; omega)
    · exact mv n 1 ((n:ℤ)-1) 1 (by omega) (by omega) (by omega)
        (by unfold Rook; dsimp only; omega)
    · exact mv 1 n 1 ((n:ℤ)-1) (by omega) (by omega) (by omega)
        (by unfold Rook; dsimp only; omega)
  have key : (Finset.Icc (0:ℤ) (4*(n:ℤ)-6)).card ≤
      (banks n (Finset.Icc (1:ℤ) ((n:ℤ)-1) ×ˢ {y} ∪
        {x} ×ˢ Finset.Icc (1:ℤ) ((n:ℤ)-1))).card := by
    refine Finset.card_le_card_of_injOn (fun k => (r x (g k).1, r y (g k).2)) ?_ ?_
    · intro k hk
      have hk' := Finset.mem_Icc.mp hk
      exact M k hk'.1 hk'.2
    · intro a ha b hb hab
      have ha' := Finset.mem_Icc.mp ha
      have hb' := Finset.mem_Icc.mp hb
      have h1 := congrArg Prod.fst hab
      have h2 := congrArg Prod.snd hab
      dsimp only at h1 h2
      have e : g a = g b := Prod.ext (rinj _ _ _ h1) (rinj _ _ _ h2)
      rw [hg, hg] at e
      split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> omega
  rw [Int.card_Icc] at key
  omega

lemma few_banks (n : ℕ) (hn : 2 < n) (W : Finset Cell)
    (hW : W = Finset.Icc (1:ℤ) ((n:ℤ)-1) ×ˢ {1} ∪ {1} ×ˢ Finset.Icc (1:ℤ) ((n:ℤ)-1)) :
    (banks n W).card ≤ 4*n-5 := by
  obtain ⟨g, hg⟩ : ∃ g : ℤ → Cell, ∀ k, g k =
      if k < (n:ℤ)-1 then (k+1, 0) else if k < 2*(n:ℤ)-2 then (0, k-n+2)
      else if k < 3*(n:ℤ)-4 then (k-2*n+4, 2) else if k < 4*(n:ℤ)-7 then (2, k-3*n+7)
      else if k = 4*(n:ℤ)-7 then ((n:ℤ), 1) else (1, (n:ℤ)) := ⟨_, fun _ => rfl⟩
  have sub : banks n W ⊆ (Finset.Icc (0:ℤ) (4*(n:ℤ)-6)).image g := by
    rintro ⟨a, b⟩ hp
    rw [mem_bk, mem_bd] at hp
    obtain ⟨⟨h1, h2⟩, ⟨c, d⟩, hw, hr⟩ := hp
    rw [hW, mem_ell] at h2 hw
    unfold Rook at hr
    dsimp only at h1 hr
    rw [Finset.mem_image]
    have K : ∀ k : ℤ, 0 ≤ k → k ≤ 4*(n:ℤ)-6 → g k = (a, b) →
        ∃ k ∈ Finset.Icc (0:ℤ) (4*(n:ℤ)-6), g k = (a, b) :=
      fun k h1 h2 h3 => ⟨k, Finset.mem_Icc.mpr ⟨h1, h2⟩, h3⟩
    have C1 : b = 0 → 1 ≤ a → a ≤ (n:ℤ)-1 →
        ∃ k ∈ Finset.Icc (0:ℤ) (4*(n:ℤ)-6), g k = (a, b) := fun _ _ _ =>
      K (a-1) (by omega) (by omega)
        (by rw [hg]; split_ifs <;> simp only [Prod.mk.injEq] <;> omega)
    have C2 : a = 0 → 1 ≤ b → b ≤ (n:ℤ)-1 →
        ∃ k ∈ Finset.Icc (0:ℤ) (4*(n:ℤ)-6), g k = (a, b) := fun _ _ _ =>
      K (b+n-2) (by omega) (by omega)
        (by rw [hg]; split_ifs <;> simp only [Prod.mk.injEq] <;> omega)
    have C3 : b = 2 → 2 ≤ a → a ≤ (n:ℤ)-1 →
        ∃ k ∈ Finset.Icc (0:ℤ) (4*(n:ℤ)-6), g k = (a, b) := fun _ _ _ =>
      K (a+2*n-4) (by omega) (by omega)
        (by rw [hg]; split_ifs <;> simp only [Prod.mk.injEq] <;> omega)
    have C4 : a = 2 → 3 ≤ b → b ≤ (n:ℤ)-1 →
        ∃ k ∈ Finset.Icc (0:ℤ) (4*(n:ℤ)-6), g k = (a, b) := fun _ _ _ =>
      K (b+3*n-7) (by omega) (by omega)
        (by rw [hg]; split_ifs <;> simp only [Prod.mk.injEq] <;> omega)
    have C5 : a = (n:ℤ) → b = 1 →
        ∃ k ∈ Finset.Icc (0:ℤ) (4*(n:ℤ)-6), g k = (a, b) := fun _ _ =>
      K (4*n-7) (by omega) (by omega)
        (by rw [hg]; split_ifs <;> simp only [Prod.mk.injEq] <;> omega)
    have C6 : a = 1 → b = (n:ℤ) →
        ∃ k ∈ Finset.Icc (0:ℤ) (4*(n:ℤ)-6), g k = (a, b) := fun _ _ =>
      K (4*n-6) (by omega) (by omega)
        (by rw [hg]; split_ifs <;> simp only [Prod.mk.injEq] <;> omega)
    rcases hw with ⟨w1, w2, w3⟩ | ⟨w1, w2, w3⟩ <;>
      rcases hr with ⟨r1, r2 | r2⟩ | ⟨r1, r2 | r2⟩
    · exact C3 (by omega) (by omega) (by omega)
    · exact C1 (by omega) (by omega) (by omega)
    · exact C5 (by omega) (by omega)
    · exact C2 (by omega) (by omega) (by omega)
    · exact C6 (by omega) (by omega)
    · exact C1 (by omega) (by omega) (by omega)
    · by_cases hb : b = 2
      · exact C3 hb (by omega) (by omega)
      · exact C4 (by omega) (by omega) (by omega)
    · exact C2 (by omega) (by omega) (by omega)
  refine (Finset.card_le_card sub).trans (Finset.card_image_le.trans ?_)
  rw [Int.card_Icc]
  omega

lemma upper_bound (n : ℕ) (h : Cell → ℕ) (W : Finset Cell) (v : ℕ) (T : Terrain n h)
    (hb : ∀ p ∈ banks n W, v ≤ h p) : (banks n W).card ≤ (n+1)^2 + 1 - v := by
  rw [← Nat.card_Icc]
  refine Finset.card_le_card_of_injOn h ?_ ?_
  · intro p hp
    have hp1 := ((mem_bk n W p).mp hp).1.1
    exact Finset.mem_Icc.mpr ⟨hb p hp, (T.range p hp1).2⟩
  · intro p hp q hq e
    exact T.inj ((mem_bk n W p).mp hp).1.1 ((mem_bk n W q).mp hq).1.1 e

lemma build_lake (n : ℕ) (hn : 2 ≤ n) (W : Finset Cell)
    (hW : W = Finset.Icc (1:ℤ) ((n:ℤ)-1) ×ˢ {1} ∪ {1} ×ˢ Finset.Icc (1:ℤ) ((n:ℤ)-1)) :
    (n+1)^2 + 1 - (banks n W).card ∈ spillLevels n := by
  have hsB : ((1, 0) : Cell) ∈ banks n W := by
    rw [mem_bk, mem_bd, hW, mem_ell]
    refine ⟨by dsimp only; omega, (1, 1), by rw [mem_ell]; omega,
      by unfold Rook; dsimp only; omega⟩
  have hsb : ((1, 0) : Cell) ∈ board n := ((mem_bk _ _ _).mp hsB).1.1
  obtain ⟨c, hc⟩ : ∃ c : Cell → ℕ, ∀ p, c p =
      if p = (1, 0) then 1 else if p ∈ banks n W then 2 else 0 := ⟨_, fun _ => rfl⟩
  have cs : c (1, 0) = 1 := by rw [hc, if_pos rfl]
  have c2 : ∀ p ∈ banks n W, p ≠ (1, 0) → c p = 2 := by
    intro p hp hne
    rw [hc, if_neg hne, if_pos hp]
  have c0 : ∀ p, p ∉ banks n W → c p = 0 := by
    intro p hp
    have hne : p ≠ (1, 0) := fun e => hp (by rw [e]; exact hsB)
    rw [hc, if_neg hne, if_neg hp]
  obtain ⟨key, hkey⟩ : ∃ key : Cell → Lex (ℕ × ℕ), ∀ p,
      key p = toLex (c p, Encodable.encode p) := ⟨_, fun _ => rfl⟩
  have kinj : ∀ a b, key a = key b → a = b := by
    intro a b e
    rw [hkey, hkey] at e
    exact Encodable.encode_injective (congrArg (fun z => (ofLex z).2) e)
  have klt : ∀ a b, c a < c b → key a < key b := by
    intro a b h
    rw [hkey, hkey]
    exact Prod.Lex.left _ _ h
  obtain ⟨H, hH⟩ : ∃ H : Cell → ℕ, ∀ p,
      H p = ((board n).filter (fun q => key q ≤ key p)).card := ⟨_, fun _ => rfl⟩
  have mono : ∀ a b, b ∈ board n → key a < key b → H a < H b := by
    intro a b hb hab
    rw [hH, hH]
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨b, ?_, ?_⟩
    · intro q hq
      rw [Finset.mem_filter] at hq ⊢
      exact ⟨hq.1, hq.2.trans hab.le⟩
    · exact Finset.mem_filter.mpr ⟨hb, le_rfl⟩
    · intro h
      exact absurd (Finset.mem_filter.mp h).2 (not_le.mpr hab)
  have hcard : (board n).card = (n+1)^2 := by
    show (Finset.Icc (0:ℤ) n ×ˢ Finset.Icc (0:ℤ) n).card = (n+1)^2
    have : ((n:ℤ)+1-0).toNat = n+1 := by omega
    rw [Finset.card_product, Int.card_Icc, sq, this]
  have hsub : banks n W ⊆ board n := fun p hp => ((mem_bk _ _ _).mp hp).1.1
  have val : (n+1)^2 + 1 - (banks n W).card = H (1, 0) := by
    have e : (board n).filter (fun q => key q ≤ key (1, 0)) =
        insert ((1, 0) : Cell) (board n \ banks n W) := by
      ext q
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_sdiff]
      constructor
      · rintro ⟨hq, hle⟩
        by_cases e : q = (1, 0)
        · exact Or.inl e
        · refine Or.inr ⟨hq, fun hqB => ?_⟩
          exact absurd hle (not_le.mpr (klt (1, 0) q (by rw [cs, c2 q hqB e]; norm_num)))
      · rintro (e | ⟨hq, hqB⟩)
        · rw [e]
          exact ⟨hsb, le_rfl⟩
        · exact ⟨hq, (klt q (1, 0) (by rw [cs, c0 q hqB]; norm_num)).le⟩
    have hnot : ((1, 0) : Cell) ∉ board n \ banks n W :=
      fun h => (Finset.mem_sdiff.mp h).2 hsB
    have h1 := Finset.card_sdiff_add_card_eq_card hsub
    rw [hH, e, Finset.card_insert_eq_ite, if_neg hnot]
    omega
  rw [val]
  have m1 : min (1:ℤ) ((n:ℤ)-1) = 1 := by omega
  have m2 : max (1:ℤ) ((n:ℤ)-1) = (n:ℤ)-1 := by omega
  refine Or.inr ⟨H, W, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    rw [hH]
    exact ⟨Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, le_rfl⟩⟩,
      (Finset.card_filter_le _ _).trans_eq hcard⟩
  · intro a ha b hb e
    rcases lt_trichotomy (key a) (key b) with l | l | l
    · exact absurd e (mono a b hb l).ne
    · exact kinj a b l
    · exact absurd e (mono b a ha l).ne'
  · unfold OneBend
    refine ⟨1, (n:ℤ)-1, 1, (n:ℤ)-1, m1, m2, m1, m2, ?_⟩
    rw [m1, m2]
    exact hW
  · unfold LakeAt
    refine ⟨⟨(1, 1), by rw [hW, mem_ell]; omega⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨a, b⟩ hw
      rw [hW, mem_ell] at hw
      simp only [inside, square, Finset.mem_product, Finset.mem_Icc]
      omega
    · intro f hf p hp q hq
      have line : ∀ g : ℤ → Cell, (∀ i, 1 ≤ i → i ≤ (n:ℤ)-1 → g i ∈ W) →
          (∀ i, Rook (g i) (g (i+1))) → ∀ i, 1 ≤ i → i ≤ (n:ℤ)-1 → f (g i) = f (g 1) := by
        intro g hm hr i h1 h2
        have step : ∀ k : ℕ, (k:ℤ)+1 ≤ (n:ℤ)-1 → f (g ((k:ℤ)+1)) = f (g 1) := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ k ih =>
            intro hk
            have e : ((k+1 : ℕ) : ℤ) + 1 = ((k:ℤ)+1)+1 := by push_cast; ring
            rw [e, ← ih (by omega)]
            exact (hf _ (hm _ (by omega) (by omega)) _ (hm _ (by omega) (by omega))
              (hr ((k:ℤ)+1))).symm
        have e : (((i-1).toNat : ℕ) : ℤ) + 1 = i := by omega
        have := step (i-1).toNat (by omega)
        rwa [e] at this
      have all : ∀ w ∈ W, f w = f (1, 1) := by
        rintro ⟨a, b⟩ hw
        rw [hW, mem_ell] at hw
        rcases hw with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · rw [h3]
          exact line (fun i => (i, 1))
            (fun i _ _ => by show (i, (1:ℤ)) ∈ W; rw [hW, mem_ell]; omega)
            (fun i => Or.inr ⟨rfl, Or.inl rfl⟩) a h1 h2
        · rw [h1]
          exact line (fun j => (1, j))
            (fun i _ _ => by show ((1:ℤ), i) ∈ W; rw [hW, mem_ell]; omega)
            (fun i => Or.inl ⟨rfl, Or.inl rfl⟩) b h2 h3
      exact (all p hp).trans (all q hq).symm
    · intro w hw
      have nB : w ∉ banks n W := fun hb => ((mem_bk _ _ _).mp hb).1.2 hw
      exact mono w (1, 0) hsb (klt w (1, 0) (by rw [cs, c0 w nB]; norm_num))
    · intro p hp
      by_cases e : p = (1, 0)
      · rw [e]
      · exact (mono (1, 0) p (hsub hp) (klt (1, 0) p (by rw [cs, c2 p hp e]; norm_num))).le
    · refine ⟨(1, 0), hsB, rfl, (1, 0), Finset.mem_sdiff.mpr ⟨hsb, ?_⟩,
        Relation.ReflTransGen.refl⟩
      intro h
      have : (1:ℤ) ≤ 0 := (Finset.mem_Icc.mp (Finset.mem_product.mp h).2).1
      omega

lemma spill_value (n : ℕ) (hn : 2 ≤ n) (W : Finset Cell)
    (hW : W = Finset.Icc (1:ℤ) ((n:ℤ)-1) ×ˢ {1} ∪ {1} ×ˢ Finset.Icc (1:ℤ) ((n:ℤ)-1))
    (hmin : ∀ x y : ℤ, (x = 1 ∨ x = (n:ℤ)-1) → (y = 1 ∨ y = (n:ℤ)-1) →
      (banks n W).card ≤ (banks n (Finset.Icc (1:ℤ) ((n:ℤ)-1) ×ˢ {y} ∪
        {x} ×ˢ Finset.Icc (1:ℤ) ((n:ℤ)-1))).card) :
    highestSpill n = (n+1)^2 + 1 - (banks n W).card := by
  show sSup (spillLevels n) = _
  refine IsGreatest.csSup_eq ⟨build_lake n hn W hW, ?_⟩
  rintro v (rfl | ⟨h, V, T, ⟨x, x', y, y', a, b, c, d, hV⟩, hl⟩)
  · exact Nat.zero_le _
  · rw [a, b, c, d] at hV
    have h1 := upper_bound n h V v T hl.2.2.2.2.1
    have h2 := hmin x y (by omega) (by omega)
    rw [← hV] at h2
    have h3 : 0 < (banks n V).card := by
      obtain ⟨s, hs, _⟩ := hl.2.2.2.2.2
      exact Finset.card_pos.mpr ⟨s, hs⟩
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a285766.main := by
  have big : ∀ n : ℕ, 2 < n → (highestSpill n : ℤ) = (n:ℤ)^2-2*n+7 := by
    intro n hn
    obtain ⟨W, hW⟩ : ∃ W : Finset Cell, W = Finset.Icc (1:ℤ) ((n:ℤ)-1) ×ˢ {1} ∪
        {1} ×ˢ Finset.Icc (1:ℤ) ((n:ℤ)-1) := ⟨_, rfl⟩
    have heq : (banks n W).card = 4*n-5 :=
      le_antisymm (few_banks n hn W hW)
        (by rw [hW]; exact many_banks n hn 1 1 (Or.inl rfl) (Or.inl rfl))
    have hv := spill_value n (by omega) W hW
      (fun x y hx hy => by rw [heq]; exact many_banks n hn x y hx hy)
    rw [heq] at hv
    have h4 : 4*n - 5 ≤ (n+1)^2 + 1 := by
      have := Nat.mul_le_mul_right n (show 2 ≤ n by omega)
      have : 4*n ≤ (n+1)^2 + 1 := by nlinarith
      omega
    rw [hv, Nat.cast_sub h4, Nat.cast_sub (show 5 ≤ 4*n by omega)]
    push_cast
    ring
  have small : ∀ n : ℕ, n < 2 → highestSpill n = 0 := by
    intro n hn
    show sSup (spillLevels n) = 0
    refine IsGreatest.csSup_eq ⟨Or.inl rfl, ?_⟩
    rintro v (rfl | ⟨h, V, _, _, ⟨w, hw⟩, hsub, _⟩)
    · exact le_rfl
    · have := Finset.mem_Icc.mp (Finset.mem_product.mp (hsub hw)).1
      omega
  have two : highestSpill 2 = 6 := by
    obtain ⟨W, hW⟩ : ∃ W : Finset Cell, W = Finset.Icc (1:ℤ) (((2:ℕ):ℤ)-1) ×ˢ {1} ∪
        {1} ×ˢ Finset.Icc (1:ℤ) (((2:ℕ):ℤ)-1) := ⟨_, rfl⟩
    have B2 : banks 2 W = ({(0,1), (2,1), (1,0), (1,2)} : Finset Cell) := by
      ext ⟨a, b⟩
      rw [mem_bk, mem_bd, hW, mem_ell]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨c, d⟩, hw, hr⟩
        rw [mem_ell] at hw
        unfold Rook at hr
        dsimp only at h1 hr
        rcases hw with ⟨w1, w2, w3⟩ | ⟨w1, w2, w3⟩ <;>
          rcases hr with ⟨r1, r2 | r2⟩ | ⟨r1, r2 | r2⟩ <;> omega
      · intro h
        rcases h with h | h | h | h <;>
          exact ⟨by omega, (1, 1), by rw [mem_ell]; omega,
            by unfold Rook; dsimp only; omega⟩
    have c4 : ({(0,1), (2,1), (1,0), (1,2)} : Finset Cell).card = 4 := rfl
    have hv := spill_value 2 le_rfl W hW (fun x y hx hy => by
      have ex : x = 1 := by omega
      have ey : y = 1 := by omega
      rw [ex, ey, ← hW])
    rw [B2, c4] at hv
    exact hv
  refine ⟨big, ?_, ?_⟩
  · intro n hn
    rw [big n (by omega), big (n-1) (by omega), big (n-2) (by omega), big (n-3) (by omega),
      Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
      Nat.cast_sub (show 3 ≤ n by omega)]
    push_cast
    ring
  · have h0 : (highestSpill 0 : ℤ) = 0 := by simp [small 0 (by norm_num)]
    have h1 : (highestSpill 1 : ℤ) = 0 := by simp [small 1 (by norm_num)]
    have h2 : (highestSpill 2 : ℤ) = 6 := by simp [two]
    have h3 : (highestSpill 3 : ℤ) = 10 := (big 3 (by norm_num)).trans (by norm_num)
    have h4 : (highestSpill 4 : ℤ) = 15 := (big 4 (by norm_num)).trans (by norm_num)
    have h5 : (highestSpill 5 : ℤ) = 22 := (big 5 (by norm_num)).trans (by norm_num)
    have e1 : series highestSpill * (1 - PowerSeries.X)^3 =
        series highestSpill - (PowerSeries.X^1 * series highestSpill
          + PowerSeries.X^1 * series highestSpill + PowerSeries.X^1 * series highestSpill)
        + (PowerSeries.X^2 * series highestSpill + PowerSeries.X^2 * series highestSpill
          + PowerSeries.X^2 * series highestSpill)
        - PowerSeries.X^3 * series highestSpill := by ring
    have e2 : (PowerSeries.X : Series)^2 *
          (6 - 8*PowerSeries.X + 3*PowerSeries.X^2 + PowerSeries.X^3) =
        (PowerSeries.X^2 + PowerSeries.X^2 + PowerSeries.X^2 + PowerSeries.X^2
          + PowerSeries.X^2 + PowerSeries.X^2)
        - (PowerSeries.X^3 + PowerSeries.X^3 + PowerSeries.X^3 + PowerSeries.X^3
          + PowerSeries.X^3 + PowerSeries.X^3 + PowerSeries.X^3 + PowerSeries.X^3)
        + (PowerSeries.X^4 + PowerSeries.X^4 + PowerSeries.X^4) + PowerSeries.X^5 := by ring
    rw [e1, e2]
    ext m
    by_cases hm : m < 6
    · interval_cases m <;>
        simp only [map_add, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow,
          series, PowerSeries.coeff_mk] <;>
        norm_num [h0, h1, h2, h3, h4, h5]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k+6 := ⟨m-6, by omega⟩
      simp only [map_add, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow,
        series, PowerSeries.coeff_mk]
      simp (disch := omega) only [if_pos, if_neg, ite_true, ite_false, big, Nat.cast_sub,
        Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      ring
