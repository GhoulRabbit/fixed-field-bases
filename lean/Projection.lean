import Mathlib.Data.Set.Card
import Mathlib.Order.Directed

/-!
# Restricting finite groups of permissible permutations

A directed index set and finite sets of local data suffice. We do not
choose an infinite branch or assume a coherent tuple through the system.
-/

namespace Symmetry

structure LocalSystem (ι : Type) [SemilatticeSup ι] where
  values : ι → Type
  finite : ∀ i, Finite (values i)
  res : ∀ {i j : ι}, i ≤ j → values j → values i
  id : ∀ {i : ι} (x : values i), res (le_refl i) x = x
  comp : ∀ {i j k : ι} (a : i ≤ j) (b : j ≤ k) (x : values k),
    res a (res b x) = res (a.trans b) x
  permitted : ∀ i, Set (values i)
  down : ∀ {i j : ι} (a : i ≤ j) {x : values j}, x ∈ permitted j → res a x ∈ permitted i

attribute [instance] LocalSystem.finite

namespace LocalSystem

variable {ι : Type} [SemilatticeSup ι] (P : LocalSystem ι) {i j k : ι}

def stable (i : ι) := {x : P.values i | ∀ j, ∀ h : i ≤ j, x ∈ P.res h '' P.permitted j}

theorem stable_permitted : P.stable i ⊆ P.permitted i := by
  intro x h
  obtain ⟨y,m,rfl⟩ := h i le_rfl
  exact P.down _ m

theorem shrinking (a : i ≤ j) (b : j ≤ k) :
    P.res (a.trans b) '' P.permitted k ⊆ P.res a '' P.permitted j := by
  rintro _ ⟨x,h,rfl⟩
  exact ⟨_,P.down b h,P.comp _ _ _⟩

theorem attained (i : ι) :
    ∃ j, ∃ a : i ≤ j, P.res a '' P.permitted j = P.stable i := by
  classical
  let f (j : ι) (a : i ≤ j) := (P.res a '' P.permitted j).ncard
  have ex : ∃ n, ∃ j, ∃ a : i ≤ j, f j a = n := ⟨_,i,le_rfl,rfl⟩
  obtain ⟨j,a,v⟩ := Nat.find_spec ex
  refine ⟨j,a,Set.Subset.antisymm ?_ (fun _ h => h j a)⟩
  intro x h k b
  have left : j ≤ j ⊔ k := le_sup_left
  have right : k ≤ j ⊔ k := le_sup_right
  have min : f j a ≤ f (j ⊔ k) (a.trans left) := by
    rw [v]
    exact Nat.find_min' ex ⟨_,a.trans left,rfl⟩
  have e := Set.eq_of_subset_of_ncard_le (P.shrinking a left) min
  exact P.shrinking b right (e.symm ▸ h)

theorem eventual {u : ι} (a : i ≤ j) (b : j ≤ u)
    (h : P.res a '' P.permitted j = P.stable i) :
    P.res (a.trans b) '' P.permitted u = P.stable i :=
  Set.Subset.antisymm ((P.shrinking a b).trans h.subset) (fun _ e => e u _)

theorem onto (a : i ≤ j) : P.res a '' P.stable j = P.stable i := by
  obtain ⟨u,h,eu⟩ := P.attained i
  obtain ⟨v,k,ev⟩ := P.attained j
  have c : u ≤ u ⊔ v := le_sup_left
  have d : v ≤ u ⊔ v := le_sup_right
  rw [← P.eventual k d ev,Set.image_image]
  have fe : (fun x => P.res a (P.res (k.trans d) x)) = P.res (h.trans c) :=
    funext (P.comp a (k.trans d))
  rw [fe,P.eventual h c eu]

end LocalSystem

end Symmetry

#print axioms Symmetry.LocalSystem.stable_permitted
#print axioms Symmetry.LocalSystem.shrinking
#print axioms Symmetry.LocalSystem.attained
#print axioms Symmetry.LocalSystem.eventual
#print axioms Symmetry.LocalSystem.onto
