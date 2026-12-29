import OrbitGrowth
import Mathlib.Data.Fintype.Pi

/-!
# The pair example

At level j the enumerations of the first j+1 pairs are represented by
j previous bits and one new bit. The kernel swaps the new bit. A
difference vector on each of its cells gives a basis over any field.
-/

namespace Symmetry.PairExample

open Finset Submodule

abbrev Past (j : ℕ) := Fin j → Bool

def pairs : Cells where
  Point j := Past j × Bool
  finite j := inferInstanceAs (Finite (Past j × Bool))
  cell _ t := {(t.1,false),(t.1,true)}
  self _ t := by obtain ⟨a,b⟩ := t; cases b <;> simp
  same _ t u hu := by
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl <;> rfl
  pair _ := ⟨(fun _ => false,false),(fun _ => false,true),by simp,by simp⟩

variable {K : Type} [Field K]

theorem two_terms (x : Vec pairs K) (j : ℕ) (a : Past j) (b : Bool) :
    (∑ u ∈ pairs.cell j (a,b), x j u) = x j (a,false) + x j (a,true) := by
  change (∑ u ∈ ({(a,false),(a,true)} : Finset (Past j × Bool)), x j u) = _
  erw [sum_insert (by simp),sum_singleton]

def wt (K : Type) [Field K] : Vec pairs K :=
  fun _ t => if t.2 then 0 else 1

theorem norm (K : Type) [Field K] : Normalized (wt K) := by
  rintro j ⟨a,b⟩
  rw [two_terms]
  exact add_zero _

abbrev Index := Σ j : ℕ, Past j

def delta (K : Type) [Field K] (i : Index) : Vec pairs K :=
  Pi.single i.1 (fun t : Past i.1 × Bool =>
    if t.1 = i.2 then (if t.2 then -1 else 1) else 0)

theorem on_row (K : Type) [Field K] (j : ℕ) (a b : Past j) (t : Bool) :
    delta K ⟨j,a⟩ j (b,t) = if b = a then (if t then -1 else 1) else 0 := by
  unfold delta
  dsimp only
  erw [Pi.single_eq_same]

theorem off_row (K : Type) [Field K] {j k : ℕ} (a : Past j) (ne : k ≠ j) :
    delta K ⟨j,a⟩ k = 0 :=
  Pi.single_eq_of_ne ne _

theorem delta_at (K : Type) [Field K] (j : ℕ) (a : Past j) :
    delta K ⟨j,a⟩ j (a,false) = 1 := by simp [on_row]

theorem delta_away (K : Type) [Field K] (j : ℕ) (a : Past j) {i : Index} (ne : i ≠ ⟨j,a⟩) :
    delta K i j (a,false) = 0 := by
  obtain ⟨k,b⟩ := i
  by_cases h : j = k
  · subst k
    have l : a ≠ b := fun e => ne (e ▸ rfl)
    simp [on_row,l]
  · rw [off_row K b h]
    rfl

private theorem sum_at_pair {ι : Type*} (s : Finset ι) (w : ι → K)
    (x : ι → Vec pairs K) (j : ℕ) (q : Past j × Bool) :
    (∑ i ∈ s, w i • x i) j q = ∑ i ∈ s, w i * x i j q := by
  let L : Vec pairs K →ₗ[K] K :=
    { toFun := fun v => v j q
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact map_sum L (fun i => w i • x i) s

theorem delta_li (K : Type) [Field K] : LinearIndependent K (delta K) := by
  rw [linearIndependent_iff']
  intro s f h i hi
  obtain ⟨j,a⟩ := i
  have z := congrFun (congrFun h j) (a,false)
  rw [sum_at_pair] at z
  change (∑ b ∈ s, f b * delta K b j (a,false)) = 0 at z
  rw [sum_eq_single (⟨j,a⟩ : Index)] at z
  · simpa only [delta_at,mul_one] using z
  · intro b _ e
    rw [delta_away K j a e,mul_zero]
  · intro bad
    exact False.elim (bad hi)

theorem delta_before {n j : ℕ} (a : Past j) :
    Before n (delta K ⟨j,a⟩) ↔ j < n := by
  constructor
  · intro h
    by_contra! p
    exact one_ne_zero ((delta_at K j a).symm.trans (h j p _))
  · intro h k hk t
    rw [off_row _ _ (show k ≠ j by omega)]
    rfl

theorem delta_stage {n j : ℕ} (h : j < n) (a : Past j) : delta K ⟨j,a⟩ ∈ stage pairs K n := by
  refine ⟨(delta_before a).mpr h,?_⟩
  rintro k ⟨b,t⟩
  rw [two_terms]
  by_cases e : k = j
  · subst k
    rw [on_row,on_row]
    split <;> simp
  · rw [off_row K a e]
    exact zero_add _

def family (K : Type) [Field K] := Set.range (delta K)

theorem delta_slice {j n : ℕ} (h : j < n) (a : Past j) :
    delta K ⟨j,a⟩ ∈ slice (family K) n :=
  ⟨⟨_,rfl⟩,(delta_before a).mpr h⟩

theorem expanded_row {x : Vec pairs K} (z : Augmented x) (j : ℕ) :
    (∑ a : Past j, x j (a,false) • delta K ⟨j,a⟩) = Pi.single j (x j) := by
  funext k
  by_cases e : k = j
  · subst k
    rw [Pi.single_eq_same]
    funext q
    obtain ⟨b,t⟩ := q
    rw [sum_at_pair, sum_eq_single b]
    · cases t
      · simp [on_row]
      · have u := z j (b,true)
        rw [two_terms] at u
        simp [on_row]
        exact (neg_eq_of_add_eq_zero_right u)
    · intro a _ ne
      simp [on_row,ne.symm]
    · simp
  · rw [Pi.single_eq_of_ne e]
    funext t
    simp [off_row K _ e]

theorem covers (K : Type) [Field K] (n : ℕ) :
    stage pairs K n ≤ span K (slice (family K) n) := by
  intro x hx
  have eq : x = ∑ j ∈ range n, Pi.single j (x j) := by
    funext k
    rw [Finset.sum_apply,sum_eq_single k]
    · rw [Pi.single_eq_same]
    · intro j _ ne
      exact Pi.single_eq_of_ne ne.symm _
    · intro h
      rw [Pi.single_eq_same]
      exact funext (hx.1 k (le_of_not_gt (mt mem_range.mpr h)))
  rw [eq]
  apply sum_mem
  intro j hj
  rw [← expanded_row hx.2 j]
  apply sum_mem
  exact fun a _ => smul_mem _ _ (subset_span (delta_slice (mem_range.mp hj) a))

theorem basis (K : Type) [Field K] : FullBasis (family K) := by
  refine ⟨(linearIndepOn_range_iff (delta_li K).injective id).mpr (delta_li K),?_⟩
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨⟨j,a⟩,rfl⟩
    exact le_iSup (stage pairs K) (j+1) (delta_stage (Nat.lt_succ_self _) a)
  · exact iSup_le (fun n => (covers K n).trans (span_mono (fun _ h => h.1)))

theorem every_step (K : Type) [Field K] (j : ℕ) :
    Step (family K) j j (j+1) := by
  let b := basis K
  let a : Past j := fun _ => false
  exact ⟨le_rfl,Nat.lt_succ_self _,b.slice_finite _,b.independent.mono (fun _ h => h.1),
    b.in_stage,covers K j,_,delta_slice (Nat.lt_succ_self _) a,
    fun h => Nat.lt_irrefl _ ((delta_before a).mp h)⟩

theorem all_steps (K : Type) [Field K] (n : ℕ) : Chain (family K) 0 n n := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .next ih (every_step K n)

end Symmetry.PairExample

#print axioms Symmetry.PairExample.two_terms
#print axioms Symmetry.PairExample.norm
#print axioms Symmetry.PairExample.on_row
#print axioms Symmetry.PairExample.off_row
#print axioms Symmetry.PairExample.delta_at
#print axioms Symmetry.PairExample.delta_away
#print axioms Symmetry.PairExample.delta_li
#print axioms Symmetry.PairExample.delta_before
#print axioms Symmetry.PairExample.delta_stage
#print axioms Symmetry.PairExample.delta_slice
#print axioms Symmetry.PairExample.expanded_row
#print axioms Symmetry.PairExample.covers
#print axioms Symmetry.PairExample.basis
#print axioms Symmetry.PairExample.every_step
#print axioms Symmetry.PairExample.all_steps
