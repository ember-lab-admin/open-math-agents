import Mathlib

/-! # MathOverflow 509602: factorization systems on Set

Reading taken: the question asks for a classification on the category of spaces, which is open-ended.
The first precise claim in the text is the asker's conjecture that there are exactly four orthogonal
factorization systems on Set: (all, iso), (iso, all), (surjection, injection), and
(maps reflecting nonemptiness, bijections or maps with empty domain). That claim is formalized.

Conventions: Set is the category of types in `Type` and functions. An orthogonal factorization
system is the standard one: every map factors as a left map followed by a right map, the left class
is exactly the class of maps with unique lifting against all right maps, and the right class is
exactly the class of maps with unique lifting against all left maps. Exactly four means that the
systems are precisely the four listed pairs and that these pairs are pairwise distinct.
-/

namespace OMA.S_mo_509602

abbrev MapClass : Type 1 := ∀ (A B : Type), (A → B) → Prop

def Orth {A B X Y : Type} (f : A → B) (g : X → Y) : Prop :=
  ∀ (u : A → X) (v : B → Y), g ∘ u = v ∘ f → ∃! d : B → X, d ∘ f = u ∧ g ∘ d = v

structure IsOFS (L R : MapClass) : Prop where
  factor : ∀ (A B : Type) (f : A → B),
    ∃ (X : Type) (l : A → X) (r : X → B), L A X l ∧ R X B r ∧ r ∘ l = f
  left : ∀ (A B : Type) (f : A → B),
    L A B f ↔ ∀ (X Y : Type) (g : X → Y), R X Y g → Orth f g
  right : ∀ (X Y : Type) (g : X → Y),
    R X Y g ↔ ∀ (A B : Type) (f : A → B), L A B f → Orth f g

def allMaps : MapClass := fun _ _ _ => True

def bijections : MapClass := fun _ _ f => Function.Bijective f

def surjections : MapClass := fun _ _ f => Function.Surjective f

def injections : MapClass := fun _ _ f => Function.Injective f

def reflectsNonempty : MapClass := fun A B _ => Nonempty B → Nonempty A

def bijOrEmpty : MapClass := fun A _ f => Function.Bijective f ∨ IsEmpty A

theorem main :
    (∀ L R : MapClass, IsOFS L R ↔
      (L = allMaps ∧ R = bijections) ∨ (L = bijections ∧ R = allMaps) ∨
      (L = surjections ∧ R = injections) ∨ (L = reflectsNonempty ∧ R = bijOrEmpty)) ∧
    [(allMaps, bijections), (bijections, allMaps), (surjections, injections),
      (reflectsNonempty, bijOrEmpty)].Nodup := by
  sorry

end OMA.S_mo_509602
