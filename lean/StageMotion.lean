import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Field.Basic

/-!
# Finite records of a family of vectors and a system of weights

Levels start at zero. The prefix of length n contains levels j < n.
Motions act on each finite coordinate set by a permutation. No order
on these sets or choice of an origin in each one is required.
-/

namespace Symmetry

structure Cells where
  Point : ℕ → Type
  finite : ∀ j, Finite (Point j)
  cell : ∀ j, Point j → Finset (Point j)
  self : ∀ j t, t ∈ cell j t
  same : ∀ j t u, u ∈ cell j t → cell j u = cell j t
  pair : ∀ j, ∃ t u, u ∈ cell j t ∧ t ≠ u

attribute [instance] Cells.finite

abbrev Vec (T : Cells) (K : Type) := ∀ i, T.Point i → K
abbrev Motion (T : Cells) := ∀ i, Equiv.Perm (T.Point i)
abbrev Data (T : Cells) (K : Type) := Set (Vec T K) × Vec T K

variable {T : Cells} {K : Type} [Field K]

def Before (n : ℕ) (x : Vec T K) : Prop := ∀ j, n ≤ j → ∀ t, x j t = 0

theorem Before.mono {n m : ℕ} {x : Vec T K} (h : Before n x) (l : n ≤ m) :
    Before m x := fun j p => h j (l.trans p)

def cut (n : ℕ) (x : Vec T K) : Vec T K := fun j t => if j < n then x j t else 0

def takeData (n : ℕ) (d : Data T K) : Data T K :=
  ({x | x ∈ d.1 ∧ Before n x},cut n d.2)

theorem take_take {n m : ℕ} (l : n ≤ m) (d : Data T K) :
    takeData n (takeData m d) = takeData n d := by
  apply Prod.ext
  · ext x
    change (x ∈ d.1 ∧ Before m x) ∧ Before n x ↔ x ∈ d.1 ∧ Before n x
    exact ⟨fun p => ⟨p.1.1,p.2⟩,fun p => ⟨⟨p.1,p.2.mono l⟩,p.2⟩⟩
  · funext j t
    by_cases h : j < n
    · simp [takeData,cut,h,h.trans_le l]
    · simp [takeData,cut,h]

variable (g h : Motion T)

def push (g : Motion T) (x : Vec T K) : Vec T K :=
  fun j t => x j ((g j).symm t)

omit [Field K] in
theorem push_apply (x : Vec T K) (j : ℕ) (t : T.Point j) :
    push g x j (g j t) = x j t := by
  simp [push]

omit [Field K] in
theorem push_one (x : Vec T K) : push 1 x = x := rfl

omit [Field K] in
theorem push_mul (x : Vec T K) : push (g * h) x = push g (push h x) := rfl

omit [Field K] in
theorem push_injective : Function.Injective (push (K:=K) g) := by
  intro x y e
  funext j t
  rw [← push_apply g x j t,e,push_apply]

theorem push_before {x : Vec T K} {n : ℕ} :
    Before n (push g x) ↔ Before n x := by
  constructor
  · intro b j l t
    rw [← push_apply g x j t]
    exact b _ l _
  · intro b j l t
    exact b _ l _

def act (g : Motion T) (d : Data T K) : Data T K :=
  (push g '' d.1,push g d.2)

omit [Field K] in
theorem act_one (d : Data T K) : act 1 d = d := by
  apply Prod.ext
  · exact Set.image_id _
  · rfl

omit [Field K] in
theorem act_mul (d : Data T K) : act (g * h) d = act g (act h d) := by
  apply Prod.ext
  · change push (g*h) '' d.1 = push g '' (push h '' d.1)
    rw [Set.image_image]
    rfl
  · rfl

omit [Field K] in
theorem act_injective : Function.Injective (act (K:=K) g) := by
  intro x y e
  have b := congrArg (act g⁻¹) e
  rwa [← act_mul,← act_mul,inv_mul_cancel,act_one,act_one] at b

theorem act_take (n : ℕ) (d : Data T K) :
    act g (takeData n d) = takeData n (act g d) := by
  apply Prod.ext
  · ext x
    constructor
    · rintro ⟨y,⟨u,v⟩,rfl⟩
      exact ⟨⟨y,u,rfl⟩,(push_before g).mpr v⟩
    · rintro ⟨⟨y,u,rfl⟩,v⟩
      exact ⟨y,⟨u,(push_before g).mp v⟩,rfl⟩
  · rfl

def Fixes (g : Motion T) (n : ℕ) : Prop := ∀ j, j < n → ∀ t, g j t = t

theorem Fixes.mono {g : Motion T} {n m : ℕ} (h : Fixes g n) (l : m ≤ n) :
    Fixes g m := fun j p => h j (p.trans_le l)

theorem Fixes.trivial_on {g : Motion T} {n : ℕ} (h : Fixes g n) {x : Vec T K}
    (b : Before n x) : push g x = x := by
  funext j t
  rcases lt_or_ge j n with k|k
  · simpa only [h j k t] using push_apply g x j t
  · exact ((push_before g).mpr b j k t).trans (b _ k _).symm

theorem Fixes.record {g : Motion T} {n : ℕ} (h : Fixes g n) (d : Data T K) :
    act g (takeData n d) = takeData n d := by
  apply Prod.ext
  · ext x
    constructor
    · rintro ⟨y,a,rfl⟩
      have b : Before n y := a.2
      rw [h.trivial_on b]
      exact a
    · intro a
      exact ⟨x,a,h.trivial_on a.2⟩
  · change push g (cut n d.2) = cut n d.2
    apply h.trivial_on
    intro j k t
    simp [takeData,cut,not_lt.mpr k]

end Symmetry

#print axioms Symmetry.Before.mono
#print axioms Symmetry.take_take
#print axioms Symmetry.push_apply
#print axioms Symmetry.push_one
#print axioms Symmetry.push_mul
#print axioms Symmetry.push_injective
#print axioms Symmetry.push_before
#print axioms Symmetry.act_one
#print axioms Symmetry.act_mul
#print axioms Symmetry.act_injective
#print axioms Symmetry.act_take
#print axioms Symmetry.Fixes.mono
#print axioms Symmetry.Fixes.trivial_on
#print axioms Symmetry.Fixes.record
