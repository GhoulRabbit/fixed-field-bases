import Stages
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Independent cell indicators in the second space

The ambient space consists of finitely supported functions on the
disjoint union of all levels. Each cell has a private coordinate. The
proof uses a coordinate only for the one coefficient being tested.
-/

namespace Symmetry

open Submodule Finset Module

abbrev Coord (T : Cells) := Σ j, T.Point j
abbrev Free (T : Cells) (K : Type) [Zero K] := Coord T →₀ K

abbrev CellIndex (T : Cells) :=
  Σ j, {D : Finset (T.Point j) // ∃ t, D = T.cell j t}

variable {T : Cells} {K : Type} [Field K]

def namedCell (T : Cells) (j : ℕ) (t : T.Point j) : CellIndex T :=
  ⟨j,T.cell j t,t,rfl⟩

theorem has_name (i : CellIndex T) : ∃ j t, i = namedCell T j t := by
  rcases i with ⟨j,D,t,rfl⟩
  exact ⟨j,t,rfl⟩

noncomputable def atom (K : Type) [Field K] (j : ℕ) (t : T.Point j) : Free T K :=
  Finsupp.single ⟨j,t⟩ 1

noncomputable def indicator (K : Type) [Field K] (i : CellIndex T) : Free T K :=
  ∑ t ∈ i.2.val, atom (T:=T) K i.1 t

theorem indicator_at (K : Type) [Field K] (j : ℕ) (t : T.Point j) :
    indicator K (namedCell T j t) ⟨j,t⟩ = 1 := by
  classical
  change (∑ u ∈ T.cell j t, atom (T:=T) K j u) ⟨j,t⟩ = 1
  rw [Finsupp.finset_sum_apply,sum_eq_single t]
  · simp [atom]
  · intro u _ hu
    simp [atom,Finsupp.single_apply,hu]
  · intro a
    exact False.elim (a (T.self j t))

theorem indicator_away (K : Type) [Field K] (j : ℕ) (t : T.Point j) (i : CellIndex T)
    (ne : i ≠ namedCell T j t) : indicator K i ⟨j,t⟩ = 0 := by
  classical
  obtain ⟨k,u,rfl⟩ := has_name i
  change (∑ a ∈ T.cell k u, atom (T:=T) K k a) ⟨j,t⟩ = 0
  rw [Finsupp.finset_sum_apply]
  apply sum_eq_zero
  intro a ha
  have diff : (⟨k,a⟩ : Coord T) ≠ ⟨j,t⟩ := by
    intro eq
    cases eq
    apply ne
    unfold namedCell
    congr 1
    exact Subtype.ext (T.same j u t ha).symm
  simp [atom,Finsupp.single_apply,diff]

theorem independent_cells (T : Cells) (K : Type) [Field K] :
    LinearIndependent K (indicator (T:=T) K) := by
  rw [linearIndependent_iff']
  intro s f h i hi
  obtain ⟨j,t,rfl⟩ := has_name i
  have z := DFunLike.congr_fun h (⟨j,t⟩ : Coord T)
  rw [Finsupp.finset_sum_apply,sum_eq_single (namedCell T j t)] at z
  · simpa only [Finsupp.smul_apply,indicator_at,smul_eq_mul,mul_one,
      Finsupp.zero_apply] using z
  · intro a _ e
    rw [Finsupp.smul_apply,indicator_away K j t a e,smul_zero]
  · intro bad
    exact False.elim (bad hi)

end Symmetry

#print axioms Symmetry.has_name
#print axioms Symmetry.indicator_at
#print axioms Symmetry.indicator_away
#print axioms Symmetry.independent_cells
