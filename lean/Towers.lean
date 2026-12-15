import OrbitGrowth

/-!
# From groups acting by restriction to the orbit obstruction

All actions are written on the product of the coordinate sets by
extending a prefix motion with identity permutations. At level j the
kernel consists of motions in the group of length j+1 acting trivially
on all levels below j. Kernel orbits supply the cells for the vector
space construction.
-/

namespace Symmetry

structure Tower where
  point : ℕ → Type
  finite : ∀ j, Finite (point j)
  groups : ℕ → Subgroup (∀ j, Equiv.Perm (point j))
  extend : ∀ r m, r ≤ m → ∀ g ∈ groups r,
    ∃ h ∈ groups m, ∀ i, i < r → h i = g i
  moves : ∀ j, ∃ g ∈ groups (j+1), (∀ i, i < j → g i = 1) ∧
    ∃ t : point j, g j t ≠ t

attribute [instance] Tower.finite

namespace Tower

variable (P : Tower)

def reached (j : ℕ) (t u : P.point j) : Prop :=
  ∃ g ∈ P.groups (j+1), (∀ i, i < j → g i = 1) ∧ g j t = u

theorem stays (j : ℕ) (t : P.point j) : P.reached j t t :=
  ⟨1,one_mem _,fun _ _ => rfl,rfl⟩

theorem reverse {j : ℕ} {t u : P.point j} (a : P.reached j t u) :
    P.reached j u t := by
  obtain ⟨g,m,h,rfl⟩ := a
  refine ⟨g⁻¹,inv_mem m,fun i hi => ?_,?_⟩
  · change (g i)⁻¹ = 1
    rw [h i hi,inv_one]
  · exact (g j).symm_apply_apply _

theorem compose {j : ℕ} {t u v : P.point j} (a : P.reached j t u)
    (b : P.reached j u v) : P.reached j t v := by
  obtain ⟨g,mg,fg,rfl⟩ := a
  obtain ⟨h,mh,fh,rfl⟩ := b
  refine ⟨h*g,mul_mem mh mg,fun i hi => ?_,rfl⟩
  change h i * g i = 1
  rw [fh i hi,fg i hi,one_mul]

noncomputable def orbit (j : ℕ) (t : P.point j) : Finset (P.point j) :=
  (Set.toFinite {u | P.reached j t u}).toFinset

theorem mem_orbit {j : ℕ} {t u : P.point j} : u ∈ P.orbit j t ↔ P.reached j t u :=
  Set.Finite.mem_toFinset _

noncomputable def cells : Cells where
  Point := P.point
  finite := P.finite
  cell := P.orbit
  self j t := P.mem_orbit.mpr (P.stays j t)
  same j t u hu := by
    ext a
    have b := P.mem_orbit.mp hu
    rw [P.mem_orbit,P.mem_orbit]
    exact ⟨P.compose b,P.compose (P.reverse b)⟩
  pair j := by
    obtain ⟨g,mg,h,t,ne⟩ := P.moves j
    exact ⟨t,g j t,P.mem_orbit.mpr ⟨g,mg,h,rfl⟩,ne.symm⟩

theorem locally_full (m : ℕ) : LocallyFull (T:=P.cells) (P.groups m) m := by
  intro j l t u hu
  obtain ⟨g,mg,fg,c⟩ := P.mem_orbit.mp hu
  obtain ⟨h,mh,p⟩ := P.extend (j+1) m l g mg
  refine ⟨h,mh,?_,?_⟩
  · intro i k x
    change h i x = x
    rw [p i (Nat.lt_succ_of_lt k),fg i k]
    rfl
  · change h j t = u
    rw [p j (Nat.lt_succ_self _),c]

variable {K : Type} [Field K] {B : Set (Vec P.cells K)} {w : Vec P.cells K}

/-- Quantitative conclusion for a specified finite prefix. -/
theorem growth {r n k : ℕ} (c : Chain B r n k) (f : NormAt w n) :
    Many (P.groups n) (B,w) n (2^k) :=
  c.exponential f (P.locally_full _)

/-- For every requested exponent there is a terminal prefix. -/
theorem exponential (b : FullBasis B) (f : Normalized w) (k : ℕ) :
    ∃ m, Many (P.groups m) (B,w) m (2^k) := by
  obtain ⟨m,c⟩ := b.chain 0 k
  exact ⟨m,P.growth c (f.at_prefix m)⟩

/-- Proposition on finite witness sets in the paper. -/
theorem obstruction (F : Finset (Data P.cells K)) (h : (B,w) ∈ F) (b : FullBasis B)
    (f : Normalized w) :
    ∃ m, ∃ g ∈ P.groups m, act g '' (takeData m '' (↑F : Set (Data P.cells K))) ≠
      takeData m '' (↑F : Set (Data P.cells K)) :=
  finite_obstruction (T:=P.cells) P.groups P.locally_full F h b f

end Tower

end Symmetry

#print axioms Symmetry.Tower.stays
#print axioms Symmetry.Tower.reverse
#print axioms Symmetry.Tower.compose
#print axioms Symmetry.Tower.mem_orbit
#print axioms Symmetry.Tower.locally_full
#print axioms Symmetry.Tower.growth
#print axioms Symmetry.Tower.exponential
#print axioms Symmetry.Tower.obstruction
