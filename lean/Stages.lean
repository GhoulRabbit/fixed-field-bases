import StageMotion
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The filtered space of vectors of sum zero on every cell
-/

namespace Symmetry

open Submodule Finset

variable {T : Cells} {K : Type} [Field K]

def Augmented (x : Vec T K) : Prop :=
  ∀ j t, ∑ u ∈ T.cell j t, x j u = 0

def Normalized (w : Vec T K) : Prop :=
  ∀ j t, ∑ u ∈ T.cell j t, w j u = 1

def stage (T : Cells) (K : Type) [Field K] (n : ℕ) : Submodule K (Vec T K) where
  carrier := {x | Before n x ∧ Augmented x}
  zero_mem' := ⟨fun _ _ _ => rfl,fun _ _ => by simp⟩
  add_mem' := by
    intro x y hx hy
    refine ⟨fun j h t => ?_,fun j t => ?_⟩
    · change x j t + y j t = 0
      rw [hx.1 j h,hy.1 j h,zero_add]
    · simp only [Pi.add_apply,sum_add_distrib,hx.2 j t,hy.2 j t,zero_add]
  smul_mem' := by
    intro a x hx
    refine ⟨fun j h t => ?_,fun j t => ?_⟩
    · change a * x j t = 0
      rw [hx.1 j h,mul_zero]
    · simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,hx.2 j t,mul_zero]

theorem stage_mono : Monotone (stage T K) :=
  fun _ _ l _ h => ⟨h.1.mono l,h.2⟩

theorem stage_finite (T : Cells) (K : Type) [Field K] (n : ℕ) :
    FiniteDimensional K (stage T K n) := by
  let p : stage T K n →ₗ[K] (∀ j : Fin n, T.Point j.val → K) :=
    { toFun := fun x j => x.val j.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective p
  intro a b h
  apply Subtype.ext
  funext j t
  rcases lt_or_ge j n with l|l
  · exact congrFun (congrFun h ⟨j,l⟩) t
  · exact (a.property.1 _ l _).trans (b.property.1 _ l _).symm

/-- Each new level has a nonzero augmentation vector in every characteristic. -/
theorem new_vector (T : Cells) (K : Type) [Field K] (j : ℕ) :
    ∃ x ∈ stage T K (j+1), ¬Before j x := by
  classical
  obtain ⟨t,u,tu,ne⟩ := T.pair j
  let f : T.Point j → K := fun i =>
    (if t = i then 1 else 0) - (if u = i then 1 else 0)
  let x : Vec T K := Pi.single j f
  have atj : x j = f := Pi.single_eq_same _ _
  have away (i : ℕ) (hi : i ≠ j) : x i = 0 := Pi.single_eq_of_ne hi _
  refine ⟨x,⟨?_,?_⟩,?_⟩
  · intro i hi a
    rw [away i (by omega)]
    rfl
  · intro i a
    by_cases h : i = j
    · subst i
      have ht : t ∈ T.cell j a ↔ u ∈ T.cell j a := by
        constructor
        · intro o
          exact (T.same j a t o) ▸ tu
        · intro o
          rw [← T.same j a u o,T.same j t u tu]
          exact T.self j t
      rw [atj]
      simp only [f,sum_sub_distrib,sum_ite_eq,ht,sub_self]
    · simp [away i h]
  · intro hx
    have z := hx j le_rfl t
    rw [atj] at z
    simp [f,ne.symm] at z

/-- A basis in the ambient coordinate space. No prefix is presumed to
be spanned by the part of the basis already visible there. -/
structure FullBasis (B : Set (Vec T K)) : Prop where
  independent : LinearIndepOn K id B
  spans : span K B = ⨆ n, stage T K n

variable {B : Set (Vec T K)}

def slice (B : Set (Vec T K)) (n : ℕ) := {x ∈ B | Before n x}

theorem slice_mono (B : Set (Vec T K)) : Monotone (slice B) :=
  fun _ _ h _ x => ⟨x.1,x.2.mono h⟩

namespace FullBasis

variable (b : FullBasis B)
include b

theorem appears {x : Vec T K} (h : x ∈ B) : ∃ n, x ∈ stage T K n := by
  have t : x ∈ span K B := subset_span h
  rw [b.spans,mem_iSup_of_directed _ stage_mono.directed_le] at t
  exact t

theorem in_stage {n : ℕ} : slice B n ⊆ stage T K n := by
  intro x h
  obtain ⟨_,a⟩ := b.appears h.1
  exact ⟨h.2,a.2⟩

theorem slice_finite (n : ℕ) : (slice B n).Finite := by
  letI := stage_finite T K n
  let f : slice B n → stage T K n := fun x => ⟨x.val,b.in_stage x.property⟩
  have q : LinearIndependent K f := by
    apply LinearIndependent.of_comp (stage T K n).subtype
    exact (b.independent.mono (show slice B n ⊆ B from fun _ h => h.1)).linearIndependent
  exact Set.finite_coe_iff.mp q.finite

theorem all_slices : (⋃ n, slice B n) = B := by
  ext x
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨_,v⟩
    exact v.1
  · intro v
    obtain ⟨n,i⟩ := b.appears v
    exact ⟨n,v,i.1⟩

theorem covered (r : ℕ) : ∃ s, r ≤ s ∧ stage T K r ≤ span K (slice B s) := by
  let f : ℕ → Submodule K (Vec T K) := fun n => span K (slice B n)
  have mono : Monotone f := fun _ _ h => span_mono (slice_mono B h)
  have l : stage T K r ≤ sSup (Set.range f) := by
    change stage T K r ≤ ⨆ n, span K (slice B n)
    rw [← span_iUnion,b.all_slices,b.spans]
    exact le_iSup _ _
  have c := (fg_iff_compact _).mp (Module.Finite.iff_fg.mp (stage_finite T K r))
  obtain ⟨_,⟨s,rfl⟩,p⟩ :=
    (CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le _ _).mp c
      (Set.range f) (Set.range_nonempty f) mono.directed_le.directedOn_range l
  exact ⟨max r s,le_max_left _ _,p.trans (mono (le_max_right _ _))⟩

theorem later (s : ℕ) : ∃ m, s < m ∧ ∃ x ∈ slice B m, ¬Before s x := by
  have fresh : ∃ x ∈ B, ¬Before s x := by
    by_contra! h
    have k : B ⊆ slice B s := fun x hx => ⟨hx,h x hx⟩
    have a : span K B ≤ stage T K s := span_le.mpr (k.trans b.in_stage)
    obtain ⟨x,hx,hn⟩ := new_vector T K s
    exact hn (a (b.spans.symm ▸ (le_iSup (stage T K) (s+1) hx))).1
  obtain ⟨x,hx,o⟩ := fresh
  obtain ⟨m,p⟩ := b.appears hx
  exact ⟨m,lt_of_not_ge (fun t => o (p.1.mono t)),x,⟨hx,p.1⟩,o⟩

end FullBasis

end Symmetry

#print axioms Symmetry.stage_mono
#print axioms Symmetry.stage_finite
#print axioms Symmetry.new_vector
#print axioms Symmetry.slice_mono
#print axioms Symmetry.FullBasis.appears
#print axioms Symmetry.FullBasis.in_stage
#print axioms Symmetry.FullBasis.slice_finite
#print axioms Symmetry.FullBasis.all_slices
#print axioms Symmetry.FullBasis.covered
#print axioms Symmetry.FullBasis.later
