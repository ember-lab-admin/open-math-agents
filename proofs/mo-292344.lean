import OMAStatements.S_mo_292344
import Mathlib

open CategoryTheory Opposite Simplicial
open OMA.S_mo_292344

namespace MO292

structure CvR {n : ℕ} (R : Fin n → Fin n → Prop) : Prop where
  r : ∀ i, R i i
  s : ∀ i j, R i j → R j i
  tr : ∀ i j k, R i j → R j k → R i k
  cv : ∀ i j k, i ≤ j → j ≤ k → R i k → R i j

structure Gd {n : ℕ} (p : (Fin n → Prop) × (Fin n → Fin n → Prop)) : Prop where
  base : CvR p.2
  down : ∀ i j, i ≤ j → p.1 j → p.1 i
  compat : ∀ i j, p.1 i → (p.2 i j ↔ p.1 j)

abbrev A (n : ℕ) : Type := {R : Fin n → Fin n → Prop // CvR R}

abbrev B (n : ℕ) : Type := {p : (Fin n → Prop) × (Fin n → Fin n → Prop) // Gd p}

def xmap {n m : ℕ} (f : Fin m →o Fin n) (x : A n) : A m :=
  ⟨fun i j => x.1 (f i) (f j),
    ⟨fun _ => x.2.r _, fun _ _ => x.2.s _ _, fun _ _ _ => x.2.tr _ _ _,
      fun _ _ _ a b => x.2.cv _ _ _ (f.monotone a) (f.monotone b)⟩⟩

def ymap {n m : ℕ} (f : Fin m →o Fin n) (x : B n) : B m :=
  ⟨(fun i => x.1.1 (f i), fun i j => x.1.2 (f i) (f j)),
    ⟨(xmap f ⟨x.1.2, x.2.base⟩).2, fun _ _ h => x.2.down _ _ (f.monotone h),
      fun _ _ => x.2.compat _ _⟩⟩

def XS : SimplexCategoryᵒᵖ ⥤ Type where
  obj a := A (a.unop.len + 1)
  map f := ↾(xmap f.unop.toOrderHom)
  map_id _ := rfl
  map_comp _ _ := rfl

def YS : SimplexCategoryᵒᵖ ⥤ Type where
  obj a := B (a.unop.len + 1)
  map f := ↾(ymap f.unop.toOrderHom)
  map_id _ := rfl
  map_comp _ _ := rfl

def aug (F : SimplexCategoryᵒᵖ ⥤ Type) : F ⟶ (Functor.const SimplexCategoryᵒᵖ).obj Unit where
  app _ := ↾(fun _ => ())
  naturality := by intros; rfl

def XA : SSet.Augmented.{0} := { left := XS, right := Unit, hom := aug XS }

def YA : SSet.Augmented.{0} := { left := YS, right := Unit, hom := aug YS }

def xinc {n : ℕ} (x : A n) : B n :=
  ⟨(fun _ => False, x.1), ⟨x.2, fun _ _ _ h => h, fun _ _ h => h.elim⟩⟩

def yret {n : ℕ} (x : B n) : A n := ⟨x.1.2, x.2.base⟩

def incL : XS ⟶ YS where
  app _ := ↾(xinc)
  naturality := by intros; rfl

def retL : YS ⟶ XS where
  app _ := ↾(yret)
  naturality := by intros; rfl

def inc : XA ⟶ YA := { left := incL, right := 𝟙 Unit, w := by rfl }

def ret : YA ⟶ XA := { left := retL, right := 𝟙 Unit, w := by rfl }

def cz {n : ℕ} (z : Fin n → Prop) : Fin (n + 1) → Prop :=
  Fin.cons (α := fun _ => Prop) True z

def cr {n : ℕ} (z : Fin n → Prop) (R : Fin n → Fin n → Prop) :
    Fin (n + 1) → Fin (n + 1) → Prop :=
  Fin.cons (α := fun _ => Fin (n + 1) → Prop) (cz z)
    (fun i => Fin.cons (α := fun _ => Prop) (z i) (R i))

@[simp] lemma cz_zero {n : ℕ} (z : Fin n → Prop) : cz z 0 = True := by simp [cz]

@[simp] lemma cz_succ {n : ℕ} (z : Fin n → Prop) (i : Fin n) : cz z i.succ = z i := by
  simp [cz]

@[simp] lemma cr_zero {n : ℕ} (z : Fin n → Prop) (R : Fin n → Fin n → Prop)
    (j : Fin (n + 1)) : cr z R 0 j = cz z j := by simp [cr]

@[simp] lemma cr_succ_zero {n : ℕ} (z : Fin n → Prop) (R : Fin n → Fin n → Prop)
    (i : Fin n) : cr z R i.succ 0 = z i := by simp [cr]

@[simp] lemma cr_succ_succ {n : ℕ} (z : Fin n → Prop) (R : Fin n → Fin n → Prop)
    (i j : Fin n) : cr z R i.succ j.succ = R i j := by simp [cr]

lemma cr_col {n : ℕ} (z : Fin n → Prop) (R : Fin n → Fin n → Prop)
    (a : Fin (n + 1)) : cr z R a 0 = cz z a := by
  cases a using Fin.cases <;> simp

lemma cone_good {n : ℕ} {z : Fin n → Prop} {R : Fin n → Fin n → Prop} (h : Gd (z, R)) :
    Gd (cz z, cr z R) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> dsimp only
  · intro i
    cases i using Fin.cases <;> simp [h1]
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp
    exact h2 _ _
  · intro i j k
    cases i using Fin.cases <;> cases j using Fin.cases <;> cases k using Fin.cases <;> simp
    all_goals
      intro a b
      first
        | exact (h6 _ _ a).1 b
        | exact (h6 _ _ a).2 b
        | exact (h6 _ _ b).1 (h2 _ _ a)
        | exact h3 _ _ _ a b
  · intro i j k hij hjk a
    cases j using Fin.cases with
    | zero =>
      have hi : i = 0 := Fin.le_zero_iff.mp hij
      subst hi
      simp
    | succ j =>
      cases k using Fin.cases with
      | zero => exact absurd (Fin.le_zero_iff.mp hjk) (Fin.succ_ne_zero _)
      | succ k =>
        rw [Fin.succ_le_succ_iff] at hjk
        cases i using Fin.cases with
        | zero =>
          simp at a ⊢
          exact h5 _ _ hjk a
        | succ i =>
          rw [Fin.succ_le_succ_iff] at hij
          simp at a ⊢
          exact h4 _ _ _ hij hjk a
  · intro i j hij a
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      cases j using Fin.cases with
      | zero => exact absurd (Fin.le_zero_iff.mp hij) (Fin.succ_ne_zero _)
      | succ j =>
        rw [Fin.succ_le_succ_iff] at hij
        simp at a ⊢
        exact h5 _ _ hij a
  · intro i j a
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      simp at a
      cases j using Fin.cases with
      | zero => simp [a]
      | succ j =>
        simp
        exact h6 _ _ a

def cone {n : ℕ} (x : B n) : B (n + 1) := ⟨(cz x.1.1, cr x.1.1 x.1.2), cone_good x.2⟩

def ytop (n : ℕ) : B n :=
  ⟨(fun _ => True, fun _ _ => True), by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> intros <;> first | trivial | exact Iff.rfl⟩

def ph {n : ℕ} (p : Fin n) : Fin (n + 1) →o Fin n :=
  ⟨p.predAbove, Fin.predAbove_right_monotone p⟩

lemma B_ext {n : ℕ} {x y : B n} (h1 : ∀ i, x.1.1 i = y.1.1 i)
    (h2 : ∀ i j, x.1.2 i j = y.1.2 i j) : x = y :=
  Subtype.ext (Prod.ext (funext h1) (funext fun i => funext (h2 i)))

lemma cone_d0 {n : ℕ} (x : B n) :
    ymap (Fin.succAboveOrderEmb (0 : Fin (n + 1))).toOrderHom (cone x) = x := by
  refine B_ext (fun i => ?_) (fun i j => ?_)
  · change cz x.1.1 (Fin.succAbove 0 i) = x.1.1 i
    simp [Fin.zero_succAbove]
  · change cr x.1.1 x.1.2 (Fin.succAbove 0 i) (Fin.succAbove 0 j) = x.1.2 i j
    simp [Fin.zero_succAbove]

lemma cone_d1 (x : B 1) :
    ymap (Fin.succAboveOrderEmb (1 : Fin 2)).toOrderHom (cone x) = ytop 1 := by
  have h : ∀ i : Fin 1, (1 : Fin 2).succAbove i = 0 := fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  refine B_ext (fun i => ?_) (fun i j => ?_)
  · change cz x.1.1 ((1 : Fin 2).succAbove i) = True
    simp [h]
  · change cr x.1.1 x.1.2 ((1 : Fin 2).succAbove i) ((1 : Fin 2).succAbove j) = True
    simp [h]

lemma cone_di {n : ℕ} (i : Fin (n + 1)) (x : B (n + 1)) :
    ymap (Fin.succAboveOrderEmb i.succ).toOrderHom (cone x)
      = cone (ymap (Fin.succAboveOrderEmb i).toOrderHom x) := by
  refine B_ext (fun a => ?_) (fun a b => ?_)
  · change cz x.1.1 (i.succ.succAbove a) = cz (fun k => x.1.1 (i.succAbove k)) a
    cases a using Fin.cases <;> simp [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ]
  · change cr x.1.1 x.1.2 (i.succ.succAbove a) (i.succ.succAbove b)
      = cr (fun k => x.1.1 (i.succAbove k))
          (fun k l => x.1.2 (i.succAbove k) (i.succAbove l)) a b
    cases a using Fin.cases <;> cases b using Fin.cases <;>
      simp [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ]

lemma cone_si {n : ℕ} (i : Fin n) (x : B n) :
    ymap (ph i.succ) (cone x) = cone (ymap (ph i) x) := by
  have h0 : i.succ.predAbove 0 = 0 := by
    first | rfl | simp [Fin.predAbove]
  refine B_ext (fun a => ?_) (fun a b => ?_)
  · change cz x.1.1 (i.succ.predAbove a) = cz (fun k => x.1.1 (i.predAbove k)) a
    cases a using Fin.cases <;> simp [h0, Fin.succ_predAbove_succ]
  · change cr x.1.1 x.1.2 (i.succ.predAbove a) (i.succ.predAbove b)
      = cr (fun k => x.1.1 (i.predAbove k))
          (fun k l => x.1.2 (i.predAbove k) (i.predAbove l)) a b
    cases a using Fin.cases <;> cases b using Fin.cases <;>
      simp [h0, Fin.succ_predAbove_succ]

lemma p0z (n : ℕ) : (0 : Fin (n + 1)).predAbove 0 = 0 := by
  first | rfl | simp [Fin.predAbove]

lemma p0s {n : ℕ} (a : Fin (n + 1)) : (0 : Fin (n + 1)).predAbove a.succ = a := by
  first | rfl | simp [Fin.predAbove, Fin.succ_pos]

lemma cone_tt {n : ℕ} (x : B n) :
    cone (cone x) = ymap (ph (0 : Fin (n + 1))) (cone x) := by
  refine B_ext (fun a => ?_) (fun a b => ?_)
  · change cz (cz x.1.1) a = cz x.1.1 ((0 : Fin (n + 1)).predAbove a)
    cases a using Fin.cases <;> simp [p0z, p0s]
  · change cr (cz x.1.1) (cr x.1.1 x.1.2) a b
      = cr x.1.1 x.1.2 ((0 : Fin (n + 1)).predAbove a) ((0 : Fin (n + 1)).predAbove b)
    cases a using Fin.cases <;> cases b using Fin.cases <;> simp [p0z, p0s, cr_col]

lemma cone_top : cone (ytop 1) = ymap (ph (0 : Fin 1)) (ytop 1) := by
  refine B_ext (fun i => ?_) (fun i j => ?_)
  · change cz (fun _ : Fin 1 => True) i = True
    cases i using Fin.cases <;> simp
  · change cr (fun _ : Fin 1 => True) (fun _ _ => True) i j = True
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp

def contractionY : Contraction YA where
  t' := fun _ => ytop 1
  t := fun n x => cone (n := n + 1) x
  d0_t' := fun _ => rfl
  d0_t := fun n x => cone_d0 (n := n + 1) x
  d1_t := fun x => cone_d1 x
  di_t := fun n i x => cone_di (n := n + 1) i x
  si_t := fun n i x => cone_si (n := n + 1) i x
  t_t' := fun _ => cone_top
  t_t := fun n x => cone_tt (n := n + 1) x

def xe : A 2 :=
  ⟨fun i j => i = j,
    ⟨fun _ => rfl, fun _ _ h => h.symm, fun _ _ _ h k => h.trans k,
      fun i j k a b h => by
        subst h
        exact le_antisymm a b⟩⟩

lemma eq_xe (y : A 2) (h : ¬ y.1 0 1) : y = xe := by
  have h' : ¬ y.1 1 0 := fun k => h (y.2.s _ _ k)
  have key : ∀ i j : Fin 2, y.1 i j ↔ i = j := by
    simp [Fin.forall_fin_two, y.2.r, h, h']
  exact Subtype.ext (funext fun i => funext fun j => propext (key i j))

lemma noX (c : Contraction XA) : False := by
  have hv : ∀ a b : A 1, a = b := fun a b =>
    Subtype.ext (funext fun i => funext fun j => by
      rw [Subsingleton.elim i j, Subsingleton.elim j 0]
      exact propext (iff_of_true (a.2.r 0) (b.2.r 0)))
  let v : A 1 := ⟨fun _ _ => True,
    ⟨fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial,
      fun _ _ _ _ _ _ => trivial⟩⟩
  obtain ⟨w, hw⟩ : ∃ w : A 3, w = c.t 1 xe := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : A 2, f = c.t 0 v := ⟨_, rfl⟩
  have h0 : xmap (Fin.succAboveOrderEmb (0 : Fin 3)).toOrderHom w = xe := by
    rw [hw]
    exact c.d0_t 1 xe
  have h1 : xmap (Fin.succAboveOrderEmb (1 : Fin 3)).toOrderHom w = f := by
    rw [hw, hf]
    exact (c.di_t 0 0 xe).trans (congrArg (c.t 0) (hv _ v))
  have h2 : xmap (Fin.succAboveOrderEmb (2 : Fin 3)).toOrderHom w = f := by
    rw [hw, hf]
    exact (c.di_t 0 1 xe).trans (congrArg (c.t 0) (hv _ v))
  have k0 : w.1 1 2 = ((0 : Fin 2) = 1) := congrArg (fun s : A 2 => s.1 0 1) h0
  have k1 : w.1 0 2 = f.1 0 1 := congrArg (fun s : A 2 => s.1 0 1) h1
  have k2 : w.1 0 1 = f.1 0 1 := congrArg (fun s : A 2 => s.1 0 1) h2
  have n12 : ¬ w.1 1 2 := by
    rw [k0]
    decide
  have nf : ¬ f.1 0 1 := fun h => by
    have a : w.1 0 2 := by
      rw [k1]
      exact h
    have b : w.1 0 1 := by
      rw [k2]
      exact h
    exact n12 (w.2.tr 1 0 2 (w.2.s 0 1 b) a)
  have fe : f = xe := eq_xe f nf
  have h3 : w = xmap (ph (0 : Fin 2)) f := by
    rw [hw, ← fe, hf]
    exact c.t_t 0 v
  have k3 : w.1 0 1 = f.1 0 0 := congrArg (fun s : A 3 => s.1 0 1) h3
  apply nf
  rw [← k2, k3]
  exact f.2.r 0

end MO292

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292344.main) := by
  intro H
  obtain ⟨c⟩ := H MO292.XA MO292.YA ⟨MO292.inc, MO292.ret, rfl⟩ ⟨MO292.contractionY⟩
  exact MO292.noX c
