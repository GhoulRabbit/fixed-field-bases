import PairBasis
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators

/-!
# Sharpness of the exponential bound over every field

The n independent pair swaps generate precisely 2^n possible motions.
The difference basis and normalized weights of PairBasis force 2^n
distinct records on that prefix.
-/

namespace Symmetry.PairExample

abbrev Changes (n : ℕ) := Fin n → Equiv.Perm Bool

def atBit {n : ℕ} (z : Changes n) (i : ℕ) : Equiv.Perm Bool :=
  if h : i < n then z ⟨i,h⟩ else 1

def motion {n : ℕ} (z : Changes n) : Motion pairs :=
  fun j =>
  { toFun := fun a => (fun i => atBit z i.val (a.1 i),atBit z j a.2)
    invFun := fun a => (fun i => (atBit z i.val).symm (a.1 i),(atBit z j).symm a.2)
    left_inv := by
      rintro ⟨a,b⟩
      simp
      rfl
    right_inv := by
      rintro ⟨a,b⟩
      simp
      rfl }

theorem atBit_one (n i : ℕ) : atBit (1 : Changes n) i = 1 := by
  unfold atBit
  split <;> rfl

theorem atBit_mul {n : ℕ} (x y : Changes n) (i : ℕ) :
    atBit (x*y) i = atBit x i * atBit y i := by
  by_cases h : i < n
  · simp [atBit,h]
  · simp [atBit,h]

theorem atBit_inv {n : ℕ} (x : Changes n) (i : ℕ) :
    atBit (x⁻¹) i = (atBit x i)⁻¹ := by
  by_cases h : i < n
  · simp [atBit,h]
  · simp [atBit,h]

def swaps (n : ℕ) : Subgroup (Motion pairs) where
  carrier := Set.range (motion (n:=n))
  one_mem' := by
    refine ⟨1,?_⟩
    funext j
    apply Equiv.ext
    rintro ⟨a,b⟩
    simp [motion,atBit_one]
    rfl
  mul_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    refine ⟨x*y,?_⟩
    funext j
    apply Equiv.ext
    rintro ⟨a,b⟩
    simp [motion,atBit_mul]
    rfl
  inv_mem' := by
    rintro _ ⟨x,rfl⟩
    refine ⟨x⁻¹,?_⟩
    funext j
    apply Equiv.ext
    rintro ⟨a,b⟩
    simp [motion,atBit_inv]
    rfl

theorem locally_full (n : ℕ) : LocallyFull (swaps n) n := by
  intro j l t u hu
  obtain ⟨a,b⟩ := t
  obtain ⟨c,d⟩ := u
  have eq : c = a := by
    change (c,d) ∈ ({(a,false),(a,true)} : Finset (Past j × Bool)) at hu
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hu
    exact hu.elim And.left And.left
  subst c
  let f : Changes n := fun i => if i.val = j then Equiv.swap b d else 1
  have earlier (k : ℕ) (lt : k < j) : atBit f k = 1 := by
    simp [atBit,lt.trans l,f,lt.ne]
  have now : atBit f j = Equiv.swap b d := by simp [atBit,l,f]
  refine ⟨motion f,⟨f,rfl⟩,?_,?_⟩
  · rintro k hk ⟨u,v⟩
    change ((fun i : Fin k => atBit f i.val (u i)),atBit f k v) = _
    apply Prod.ext
    · funext i
      exact congrArg (fun g : Equiv.Perm Bool => g (u i)) (earlier _ (i.isLt.trans hk))
    · exact congrArg (fun g : Equiv.Perm Bool => g v) (earlier _ hk)
  · change ((fun i : Fin j => atBit f i.val (a i)),atBit f j b) = _
    apply Prod.ext
    · funext i
      exact congrArg (fun g : Equiv.Perm Bool => g (a i)) (earlier _ i.isLt)
    · exact (congrArg (fun g : Equiv.Perm Bool => g b) now).trans (Equiv.swap_apply_left b d)

theorem upper_bound {K : Type} [Field K] {d : Data pairs K} {n q : ℕ}
    (p : Many (swaps n) d n q) : q ≤ 2^n := by
  obtain ⟨I,fi,c,f,h⟩ := p
  have a : ∀ i : I, ∃ u : Changes n, motion u = (f i).val := fun i => (f i).property
  choose s hs using a
  have l : Function.Injective s := by
    intro i j e
    apply h
    exact congrArg (fun g => act g (takeData n d)) ((hs i).symm.trans ((congrArg motion e).trans (hs j)))
  have bound := Fintype.card_le_of_injective s l
  change Fintype.card I ≤ Fintype.card (Fin n → Equiv.Perm Bool) at bound
  rw [c,Fintype.card_fun,Fintype.card_fin,Fintype.card_perm,Fintype.card_bool] at bound
  exact bound

theorem sharp (K : Type) [Field K] (n : ℕ) :
    Many (swaps n) (family K,wt K) n (2^n) ∧
    ¬Many (swaps n) (family K,wt K) n (2^n+1) :=
  ⟨(all_steps K n).exponential ((norm K).at_prefix n) (locally_full n),
    fun h => Nat.not_succ_le_self _ (upper_bound h)⟩

end Symmetry.PairExample

#print axioms Symmetry.PairExample.atBit_one
#print axioms Symmetry.PairExample.atBit_mul
#print axioms Symmetry.PairExample.atBit_inv
#print axioms Symmetry.PairExample.locally_full
#print axioms Symmetry.PairExample.upper_bound
#print axioms Symmetry.PairExample.sharp
