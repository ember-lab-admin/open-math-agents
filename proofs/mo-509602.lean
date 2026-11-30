import OMAStatements.S_mo_509602
import Mathlib

open OMA.S_mo_509602

lemma bij_left {A B X Y : Type} {f : A → B} (hf : Function.Bijective f) (g : X → Y) : Orth f g := by
  intro u v h
  obtain ⟨s, s1, s2⟩ := Function.bijective_iff_has_inverse.1 hf
  refine ⟨u ∘ s, ⟨funext fun a => congrArg u (s1 a), funext fun b => ?_⟩, fun d hd => funext fun b => ?_⟩
  · exact (congrFun h (s b)).trans (congrArg v (s2 b))
  · show d b = u (s b)
    rw [← hd.1]
    exact (congrArg d (s2 b)).symm

lemma bij_right {A B X Y : Type} (f : A → B) {g : X → Y} (hg : Function.Bijective g) : Orth f g := by
  intro u v h
  obtain ⟨s, s1, s2⟩ := Function.bijective_iff_has_inverse.1 hg
  refine ⟨s ∘ v, ⟨funext fun a => ?_, funext fun b => s2 (v b)⟩, fun d hd => funext fun b => ?_⟩
  · exact (congrArg s (congrFun h a).symm).trans (s1 (u a))
  · exact (s1 (d b)).symm.trans (congrArg s (congrFun hd.2 b))

lemma surj_inj {A B X Y : Type} {f : A → B} {g : X → Y} (hf : Function.Surjective f)
    (hg : Function.Injective g) : Orth f g := by
  intro u v h
  choose s hs using hf
  have k : ∀ b, g (u (s b)) = v b := fun b => (congrFun h (s b)).trans (congrArg v (hs b))
  refine ⟨u ∘ s, ⟨funext fun a => hg ?_, funext k⟩, fun d hd => funext fun b => hg ?_⟩
  · exact (k (f a)).trans (congrFun h a).symm
  · exact (congrFun hd.2 b).trans (k b).symm

lemma refl_empty {A B X Y : Type} {f : A → B} (hf : Nonempty B → Nonempty A) (hX : IsEmpty X)
    (g : X → Y) : Orth f g := by
  intro u v _
  have hA : IsEmpty A := ⟨fun a => hX.false (u a)⟩
  have hB : IsEmpty B := ⟨fun b => by
    obtain ⟨a⟩ := hf ⟨b⟩
    exact hA.false a⟩
  exact ⟨fun b => isEmptyElim b, ⟨funext fun a => isEmptyElim a, funext fun b => isEmptyElim b⟩,
    fun d _ => funext fun b => isEmptyElim b⟩

lemma self_orth {A B : Type} {f : A → B} (o : Orth f f) : Function.Bijective f := by
  obtain ⟨d, ⟨h1, h2⟩, _⟩ := o id id rfl
  exact Function.bijective_iff_has_inverse.2 ⟨d, congrFun h1, congrFun h2⟩

lemma sameL {L R R' : MapClass} (h : IsOFS L R) (h' : IsOFS L R') : R = R' := by
  funext X Y g
  exact propext ((h.right X Y g).trans (h'.right X Y g).symm)

lemma sameR {L L' R : MapClass} (h : IsOFS L R) (h' : IsOFS L' R) : L = L' := by
  funext X Y g
  exact propext ((h.left X Y g).trans (h'.left X Y g).symm)

theorem OMA.solution : type_of% @OMA.S_mo_509602.main := by
  have h1 : IsOFS allMaps bijections :=
    ⟨fun A B f => ⟨B, f, id, trivial, Function.bijective_id, rfl⟩,
      fun A B f => ⟨fun _ X Y g hg => bij_right f hg, fun _ => trivial⟩,
      fun X Y g => ⟨fun hg A B f _ => bij_right f hg, fun o => self_orth (o _ _ g trivial)⟩⟩
  have h2 : IsOFS bijections allMaps :=
    ⟨fun A B f => ⟨A, id, f, Function.bijective_id, trivial, rfl⟩,
      fun A B f => ⟨fun hf X Y g _ => bij_left hf g, fun o => self_orth (o _ _ f trivial)⟩,
      fun X Y g => ⟨fun _ A B f hf => bij_left hf g, fun _ => trivial⟩⟩
  have h3 : IsOFS surjections injections := by
    refine ⟨fun A B f => ?_, fun A B f => ⟨fun hf X Y g hg => surj_inj hf hg, fun o => ?_⟩,
      fun X Y g => ⟨fun hg A B f hf => surj_inj hf hg, fun o => ?_⟩⟩
    · refine ⟨Set.range f, fun a => ⟨f a, a, rfl⟩, Subtype.val, ?_, Subtype.val_injective, rfl⟩
      rintro ⟨_, a, ha⟩
      exact ⟨a, Subtype.ext ha⟩
    · intro b
      obtain ⟨d, ⟨_, hd⟩, _⟩ := o (Set.range f) B Subtype.val Subtype.val_injective
        (fun a => ⟨f a, a, rfl⟩) id rfl
      obtain ⟨a, ha⟩ := (d b).2
      exact ⟨a, ha.trans (congrFun hd b)⟩
    · intro x y hxy
      have sq : g ∘ (fun b => cond b x y) = (fun _ : Unit => g x) ∘ (fun _ : Bool => ()) := by
        funext b
        cases b <;> first | rfl | exact hxy.symm
      obtain ⟨d, ⟨hd, _⟩, _⟩ := o Bool Unit (fun _ => ()) (fun _ => ⟨true, rfl⟩) _ _ sq
      exact (congrFun hd true).symm.trans (congrFun hd false)
  have h4 : IsOFS reflectsNonempty bijOrEmpty := by
    refine ⟨fun A B f => ?_, fun A B f => ⟨fun hf X Y g hg => ?_, fun o => ?_⟩,
      fun X Y g => ⟨fun hg A B f hf => ?_, fun o => ?_⟩⟩
    · by_cases hA : Nonempty A
      · exact ⟨B, f, id, fun _ => hA, Or.inl Function.bijective_id, rfl⟩
      · exact ⟨A, id, f, id, Or.inr (not_nonempty_iff.1 hA), rfl⟩
    · rcases hg with hg | hg
      exacts [bij_right f hg, refl_empty hf hg g]
    · intro hB
      by_contra hA
      have sq : (Empty.elim : Empty → Unit) ∘ (fun a : A => ((hA ⟨a⟩).elim : Empty))
          = (fun _ : B => ()) ∘ f := funext fun a => (hA ⟨a⟩).elim
      obtain ⟨d, _⟩ := o Empty Unit Empty.elim (Or.inr inferInstance) _ _ sq
      obtain ⟨b⟩ := hB
      exact (d b).elim
    · rcases hg with hg | hg
      exacts [bij_right f hg, refl_empty hf hg g]
    · by_cases hX : IsEmpty X
      · exact Or.inr hX
      · exact Or.inl (self_orth (o X Y g (fun _ => not_isEmpty_iff.1 hX)))
  refine ⟨fun L R => ⟨fun h => ?_, ?_⟩, ?_⟩
  · by_cases hL : ∀ A B (f : A → B), L A B f → Function.Bijective f
    · have e : L = bijections := by
        funext A B f
        exact propext ⟨hL A B f, fun hf => (h.left A B f).2 fun _ _ g _ => bij_left hf g⟩
      subst e
      exact Or.inr (Or.inl ⟨rfl, sameL h h2⟩)
    simp only [not_forall] at hL
    obtain ⟨A, B, f, hf, nb⟩ := hL
    have inj : ∀ X Y (g : X → Y), R X Y g → Function.Injective g := by
      intro X Y g hg x y hxy
      classical
      have o := (h.right X Y g).1 hg A B f hf
      by_cases fi : Function.Injective f
      · have ns : ¬ Function.Surjective f := fun s => nb ⟨fi, s⟩
        simp only [Function.Surjective, not_forall] at ns
        obtain ⟨b, hb⟩ := ns
        have sq : g ∘ (fun _ : A => x) = (fun _ : B => g x) ∘ f := rfl
        have key : (fun _ : B => x) = (fun c => if ∃ a, f a = c then x else y) := by
          refine (o _ _ sq).unique ⟨rfl, rfl⟩ ⟨?_, ?_⟩
          · funext a
            show (if ∃ a', f a' = f a then x else y) = x
            exact if_pos ⟨a, rfl⟩
          · funext c
            show g (if ∃ a, f a = c then x else y) = g x
            split_ifs <;> first | rfl | exact hxy.symm
        exact (congrFun key b).trans (if_neg hb)
      · simp only [Function.Injective, not_forall] at fi
        obtain ⟨a, a', e, ne⟩ := fi
        have sq : g ∘ (fun c => if c = a then x else y) = (fun _ : B => g x) ∘ f := by
          funext c
          show g (if c = a then x else y) = g x
          split_ifs <;> first | rfl | exact hxy.symm
        obtain ⟨d, ⟨hd, _⟩, _⟩ := o _ _ sq
        have p := congrFun hd a
        have q := congrFun hd a'
        change d (f a) = if a = a then x else y at p
        change d (f a') = if a' = a then x else y at q
        rw [if_pos rfl] at p
        rw [if_neg (Ne.symm ne), ← e] at q
        exact p.symm.trans q
    by_cases hS : ∀ A B (f : A → B), L A B f → Function.Surjective f
    · have e : L = surjections := by
        funext A B f
        exact propext ⟨hS A B f, fun s => (h.left A B f).2 fun X Y g hg => surj_inj s (inj X Y g hg)⟩
      subst e
      exact Or.inr (Or.inr (Or.inl ⟨rfl, sameL h h3⟩))
    simp only [not_forall] at hS
    obtain ⟨C, D, f0, hf0, ns⟩ := hS
    simp only [Function.Surjective, not_forall] at ns
    obtain ⟨b, hb⟩ := ns
    have rr : ∀ X Y (g : X → Y), R X Y g → Function.Bijective g ∨ IsEmpty X := by
      intro X Y g hg
      rcases isEmpty_or_nonempty X with hX | hN
      · exact Or.inr hX
      have x0 : X := Classical.choice hN
      refine Or.inl ⟨inj X Y g hg, fun y => ?_⟩
      classical
      have sq : g ∘ (fun _ : C => x0) = (fun c => if ∃ a, f0 a = c then g x0 else y) ∘ f0 := by
        funext a
        show g x0 = if ∃ a', f0 a' = f0 a then g x0 else y
        exact Eq.symm (if_pos ⟨a, rfl⟩)
      obtain ⟨d, ⟨_, hd⟩, _⟩ := (h.right X Y g).1 hg C D f0 hf0 _ _ sq
      exact ⟨d b, (congrFun hd b).trans (if_neg hb)⟩
    by_cases hR : ∀ X Y (g : X → Y), R X Y g → Function.Bijective g
    · have e : R = bijections := by
        funext X Y g
        exact propext ⟨hR X Y g, fun hg => (h.right X Y g).2 fun _ _ f _ => bij_right f hg⟩
      subst e
      exact Or.inl ⟨sameR h h1, rfl⟩
    simp only [not_forall] at hR
    obtain ⟨X, Y, g0, hg0, nb0⟩ := hR
    have hX : IsEmpty X := (rr X Y g0 hg0).resolve_left nb0
    have hY : Nonempty Y := by
      by_contra hY
      refine nb0 ⟨?_, fun y => (hY ⟨y⟩).elim⟩
      intro a
      exact (hX.false a).elim
    obtain ⟨y0⟩ := hY
    have e : R = bijOrEmpty := by
      funext X' Z g
      refine propext ⟨rr X' Z g, ?_⟩
      rintro (hg | hg)
      · exact (h.right _ _ g).2 fun _ _ f _ => bij_right f hg
      refine (h.right _ _ g).2 fun A' B' f' hf' => refl_empty (fun hB => ?_) hg g
      obtain ⟨b'⟩ := hB
      by_contra hA
      have sq : g0 ∘ (fun a : A' => ((hA ⟨a⟩).elim : X)) = (fun _ : B' => y0) ∘ f' :=
        funext fun a => (hA ⟨a⟩).elim
      obtain ⟨d, _⟩ := (h.right X Y g0).1 hg0 A' B' f' hf' _ _ sq
      exact hX.false (d b')
    subst e
    exact Or.inr (Or.inr (Or.inr ⟨sameR h h4, rfl⟩))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [h1, h2, h3, h4]
  · apply List.Nodup.of_map Prod.fst
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    have key : ∀ (P Q : MapClass) (A B : Type) (f : A → B), P A B f → ¬ Q A B f → P ≠ Q :=
      fun P Q A B f hp hq h => hq (h ▸ hp)
    have es : ¬ surjections Empty Unit Empty.elim := fun h => by
      obtain ⟨x, _⟩ := h ()
      exact x.elim
    have eb : ¬ bijections Empty Unit Empty.elim := fun h => es h.2
    have er : ¬ reflectsNonempty Empty Unit Empty.elim := fun h => by
      obtain ⟨x⟩ := h ⟨()⟩
      exact x.elim
    have kb : ¬ bijections Bool Unit (fun _ => ()) := fun h => by
      have e : true = false := h.1 rfl
      cases e
    have is : ¬ surjections Unit Bool (fun _ => true) := fun h => by
      obtain ⟨x, hx⟩ := h false
      cases hx
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · exact key allMaps bijections _ _ Empty.elim trivial eb
    · exact key allMaps surjections _ _ Empty.elim trivial es
    · exact key allMaps reflectsNonempty _ _ Empty.elim trivial er
    · exact (key surjections bijections Bool Unit (fun _ => ()) (fun _ => ⟨true, rfl⟩) kb).symm
    · exact (key reflectsNonempty bijections Bool Unit (fun _ => ()) (fun _ => ⟨true⟩) kb).symm
    · exact (key reflectsNonempty surjections Unit Bool (fun _ => true) (fun _ => ⟨()⟩) is).symm
