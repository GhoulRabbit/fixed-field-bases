import FilteredSpaces
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Finite groups with surjective restrictions of strictly increasing order

At level j the coordinate set carries a faithful action of group j+1.
The lemma on directed intersections in Projection supplies surjective
restrictions in the application. The subgroup acting on the terminal
record is the image of the actual group under its diagonal action.
-/

namespace Symmetry

structure System where
  G : ℕ → Type
  [group : ∀ j, Group (G j)]
  [finite : ∀ j, Finite (G j)]
  zero : Subsingleton (G 0)
  res : ∀ {i j : ℕ}, i ≤ j → G j →* G i
  id : ∀ j (g : G j), res (le_refl j) g = g
  comp : ∀ {i j k : ℕ} (a : i ≤ j) (b : j ≤ k) (g : G k),
    res a (res b g) = res (a.trans b) g
  onto : ∀ {i j : ℕ} (a : i ≤ j), Function.Surjective (res a)
  grows : ∀ j, Nat.card (G j) < Nat.card (G (j+1))
  point : ℕ → Type
  finitePoint : ∀ j, Finite (point j)
  actOn : ∀ j, G (j+1) →* Equiv.Perm (point j)
  faithful : ∀ j, Function.Injective (actOn j)

attribute [instance] System.group System.finite System.finitePoint

namespace System

variable (P : System)

def diagonal (n : ℕ) : P.G n →* (∀ j, Equiv.Perm (P.point j)) where
  toFun g j := if h : j < n then P.actOn j (P.res h g) else 1
  map_one' := by
    funext j
    by_cases h : j < n <;> simp [h]
  map_mul' := by
    intro a b
    funext j
    by_cases h : j < n <;> simp [h]

theorem at_level {n j : ℕ} (g : P.G n) (h : j < n) :
    P.diagonal n g j = P.actOn j (P.res h g) := dite_eq_left h

theorem kernel_moves (j : ℕ) :
    ∃ g : P.G (j+1), P.res (Nat.le_succ j) g = 1 ∧ g ≠ 1 := by
  by_contra! h
  have k := (injective_iff_map_eq_one (P.res (Nat.le_succ j))).mpr h
  exact (Nat.not_le.mpr (P.grows j)) (Nat.card_le_card_of_injective _ k)

def tower : Tower where
  point := P.point
  finite := P.finitePoint
  groups n := (P.diagonal n).range
  extend r m l g hg := by
    obtain ⟨a,rfl⟩ := hg
    obtain ⟨b,e⟩ := P.onto l a
    refine ⟨_,⟨b,rfl⟩,?_⟩
    intro i k
    rw [P.at_level b (k.trans_le l),P.at_level a k,← e,P.comp]
  moves j := by
    obtain ⟨a,h,ne⟩ := P.kernel_moves j
    refine ⟨_,⟨a,rfl⟩,?_,?_⟩
    · intro i k
      have z := P.comp k (Nat.le_succ j) a
      rw [h,map_one] at z
      rw [P.at_level a (Nat.lt_succ_of_lt k),← z,map_one]
    · by_contra! t
      apply ne
      apply P.faithful j
      rw [map_one]
      apply Equiv.ext
      intro x
      have e := t x
      rw [P.at_level a (Nat.lt_succ_self _),P.id] at e
      exact e

/-- With blocks numbered from zero the kernel defining cell j is the
kernel of the homomorphism from length j+1 to length j. -/
theorem cell_eq (j : ℕ) (t u : P.point j) :
    u ∈ P.tower.cells.cell j t ↔
    ∃ g : P.G (j+1), P.res (Nat.le_succ j) g = 1 ∧ P.actOn j g t = u := by
  erw [show P.tower.cells.cell j t = P.tower.orbit j t from rfl,P.tower.mem_orbit]
  constructor
  · rintro ⟨_,⟨g,rfl⟩,h,c⟩
    refine ⟨g,?_,?_⟩
    · cases j with
      | zero => exact @Subsingleton.elim _ P.zero _ _
      | succ j =>
        apply P.faithful j
        have z := h j (Nat.lt_succ_self _)
        rw [P.at_level g (Nat.lt_succ_of_lt (Nat.lt_succ_self j))] at z
        rw [map_one]
        exact z
    · rw [P.at_level g (Nat.lt_succ_self _),P.id] at c
      exact c
  · rintro ⟨g,h,c⟩
    refine ⟨_,⟨g,rfl⟩,?_,?_⟩
    · intro i k
      have z := P.comp k (Nat.le_succ j) g
      rw [h,map_one] at z
      rw [P.at_level g (Nat.lt_succ_of_lt k),← z,map_one]
      rfl
    · rw [P.at_level g (Nat.lt_succ_self _),P.id]
      exact c

theorem obstruction {K : Type} [Field K] {B : Set (Vec P.tower.cells K)}
    {w : Vec P.tower.cells K} (F : Finset (Data P.tower.cells K))
    (h : (B,w) ∈ F) (b : FullBasis B) (f : Normalized w) :
    ∃ m, ∃ g : P.G m, act (T:=P.tower.cells) (P.diagonal m g) ''
      (takeData m '' (↑F : Set (Data P.tower.cells K))) ≠
      takeData m '' (↑F : Set (Data P.tower.cells K)) := by
  obtain ⟨m,_,⟨g,rfl⟩,z⟩ := P.tower.obstruction F h b f
  exact ⟨m,g,z⟩

end System

end Symmetry

#print axioms Symmetry.System.at_level
#print axioms Symmetry.System.kernel_moves
#print axioms Symmetry.System.cell_eq
#print axioms Symmetry.System.obstruction
