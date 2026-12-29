import Stages
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# A finite test for a change in the record

Only one sum is needed. Add all basis elements first seen between two
cuts. If this sum and the weights are invariant, the two pointwise
identities on each cell force it into an earlier subspace. The covering
condition at the first cut contradicts linear independence.
-/

namespace Symmetry

open Submodule Finset

variable {T : Cells} {K : Type} [Field K]

/-- At length n the available permutations can move any point to any
other point of its cell, while fixing every strictly earlier level. -/
def LocallyFull (G : Subgroup (Motion T)) (n : ℕ) : Prop :=
  ∀ j, j < n → ∀ t u, u ∈ T.cell j t → ∃ g ∈ G, Fixes g j ∧ g j t = u

theorem LocallyFull.mono {G : Subgroup (Motion T)} {m n : ℕ}
    (h : LocallyFull G n) (l : m ≤ n) : LocallyFull G m :=
  fun j k => h j (k.trans_le l)

def NormAt (w : Vec T K) (m : ℕ) : Prop :=
  ∀ j, j < m → ∀ t, ∑ u ∈ T.cell j t, w j u = 1

theorem Normalized.at_prefix {w : Vec T K} (h : Normalized w) (m : ℕ) :
    NormAt w m := fun j _ => h j

theorem NormAt.mono {w : Vec T K} {n m : ℕ} (h : NormAt w n) (l : m ≤ n) :
    NormAt w m := fun j a => h j (a.trans_le l)

/-- A condition involving only the records through length m. -/
structure Step (B : Set (Vec T K)) (r s m : ℕ) : Prop where
  left : r ≤ s
  right : s < m
  finite : (slice B m).Finite
  independent : LinearIndepOn K id (slice B m)
  zero_sum : slice B m ⊆ stage T K m
  cover : stage T K r ≤ span K (slice B s)
  fresh : ∃ x ∈ slice B m, ¬Before s x

variable {B : Set (Vec T K)} {r s m : ℕ}

theorem FullBasis.has_step (b : FullBasis B) (r : ℕ) : ∃ s m, Step B r s m := by
  obtain ⟨s,l,c⟩ := b.covered r
  obtain ⟨m,k,p⟩ := b.later s
  exact ⟨s,m,l,k,b.slice_finite _,b.independent.mono (fun _ h => h.1),b.in_stage,c,p⟩

def newAt (B : Set (Vec T K)) (s m : ℕ) := {x ∈ slice B m | ¬Before s x}

namespace Step

variable (e : Step B r s m)

include e

theorem bounded : (newAt B s m).Finite := e.finite.subset (fun _ h => h.1)

/-- A sum of new elements lies outside the subspace already covered. -/
theorem outside (S : Finset (Vec T K)) (eq : ∀ x, x ∈ S ↔ x ∈ newAt B s m) :
    (∑ x ∈ S, x) ∉ stage T K r := by
  classical
  obtain ⟨v,h,n⟩ := e.fresh
  have mem : v ∈ S := (eq _).mpr ⟨h,n⟩
  have hne : v ∉ span K (slice B m \ {v}) := by
    simpa using (linearIndepOn_iff_notMem_span.mp e.independent v h)
  intro a
  have j : slice B s ⊆ slice B m \ {v} := by
    intro u k
    refine ⟨slice_mono B e.right.le k,?_⟩
    intro b
    have ueq : u = v := b
    exact n (ueq ▸ k.2)
  have t : ∑ x ∈ S.erase v, x ∈ span K (slice B m \ {v}) := by
    apply sum_mem
    intro x w
    obtain ⟨z,u⟩ := mem_erase.mp w
    exact subset_span ⟨((eq x).mp u).1,z⟩
  have other := span_mono (R:=K) j (e.cover a)
  rw [← sum_erase_add _ _ mem] at other
  exact hne (by simpa using (span K (slice B m \ {v})).sub_mem other t)

theorem sum_zero (S : Finset (Vec T K)) (eq : ∀ x, x ∈ S ↔ x ∈ newAt B s m) :
    (∑ x ∈ S, x) ∈ stage T K m := by
  exact sum_mem fun x hx => e.zero_sum ((eq x).mp hx).1

end Step

/-- The two sums distinguish all characteristics, even if the size of
the cell vanishes in the field. -/
theorem vanish {x w : Vec T K} (z : Augmented x)
    {j : ℕ} (t : T.Point j) (a : ∑ u ∈ T.cell j t, w j u = 1)
    (c : ∀ u ∈ T.cell j t, x j u = x j t ∧ w j u = w j t) :
    x j t = 0 := by
  calc
    x j t = x j t * ∑ u ∈ T.cell j t, w j u := by rw [a,mul_one]
    _ = (∑ u ∈ T.cell j t, x j u) * w j t := by
      rw [mul_sum,sum_mul]
      apply sum_congr rfl
      intro u h
      rw [(c u h).1,(c u h).2]
    _ = 0 := by rw [z j t,zero_mul]

variable {w : Vec T K} {g : Motion T}

theorem stable_new (e : act g (takeData m (B,w)) = takeData m (B,w))
    {x : Vec T K} : push g x ∈ newAt B s m ↔ x ∈ newAt B s m := by
  have h : push g '' slice B m = slice B m := congrArg Prod.fst e
  have k : push g x ∈ slice B m ↔ x ∈ slice B m := by
    conv => lhs; rw [← h]
    constructor
    · rintro ⟨y,mk,ey⟩
      exact push_injective g ey ▸ mk
    · exact fun hx => ⟨x,hx,rfl⟩
  change (push g x ∈ slice B m ∧ ¬Before s (push g x)) ↔ _
  rw [k,push_before]
  rfl

theorem stable_sum (e : act g (takeData m (B,w)) = takeData m (B,w))
    (S : Finset (Vec T K)) (eq : ∀ x, x ∈ S ↔ x ∈ newAt B s m)
    (j : ℕ) (t : T.Point j) :
    (∑ x ∈ S, x) j t = (∑ x ∈ S, x) j (g j t) := by
  simp only [Finset.sum_apply]
  apply sum_bij (fun x _ => push g x)
  · intro x hx
    exact (eq _).mpr ((stable_new e).mpr ((eq _).mp hx))
  · intro _ _ _ _ hx
    exact push_injective g hx
  · intro y hy
    have p : push g (push g⁻¹ y) = y := by rw [← push_mul,mul_inv_cancel,push_one]
    exact ⟨push g⁻¹ y,(eq _).mpr ((stable_new e).mp (p.symm ▸ (eq _).mp hy)),p⟩
  · intro x _
    exact (push_apply g x j t).symm

theorem stable_weight (e : act g (takeData m (B,w)) = takeData m (B,w))
    {j : ℕ} (l : j < m) (t : T.Point j) : w j (g j t) = w j t := by
  have a : push g (cut m w) = cut m w := congrArg Prod.snd e
  have c := push_apply g (cut m w) j t
  rw [a] at c
  simpa only [cut,l,ite_true] using c

theorem Step.separate {G : Subgroup (Motion T)} (e : Step B r s m)
    (a : NormAt w m) (p : LocallyFull G m) :
    ∃ g ∈ G, Fixes g r ∧ act g (takeData m (B,w)) ≠ takeData m (B,w) := by
  by_contra! all
  let S := e.bounded.toFinset
  have eq : ∀ x, x ∈ S ↔ x ∈ newAt B s m := fun _ => e.bounded.mem_toFinset
  have z := e.sum_zero S eq
  apply e.outside S eq
  refine ⟨?_,z.2⟩
  intro j rj t
  rcases lt_or_ge j m with l|l
  · apply vanish z.2 t (a j l t)
    intro u hu
    obtain ⟨g,mg,k,rfl⟩ := p j l t u hu
    have h := all g mg (k.mono rj)
    exact ⟨(stable_sum h S eq j t).symm,stable_weight h l t⟩
  · exact z.1 _ l _

end Symmetry

#print axioms Symmetry.LocallyFull.mono
#print axioms Symmetry.Normalized.at_prefix
#print axioms Symmetry.NormAt.mono
#print axioms Symmetry.FullBasis.has_step
#print axioms Symmetry.Step.bounded
#print axioms Symmetry.Step.outside
#print axioms Symmetry.Step.sum_zero
#print axioms Symmetry.vanish
#print axioms Symmetry.stable_new
#print axioms Symmetry.stable_sum
#print axioms Symmetry.stable_weight
#print axioms Symmetry.Step.separate
