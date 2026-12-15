import BreakStep

/-!
# Exponential growth after successive finite tests

A chain ends at a finite prefix. All permutations used for the lower
bound come from the one group acting there.
-/

namespace Symmetry

variable {T : Cells} {K : Type} [Field K]

/-- At least q distinct translates of a record. -/
def Many (G : Subgroup (Motion T)) (d : Data T K) (m q : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I = q ∧
    ∃ f : I → G, Function.Injective (fun i => act (f i).val (takeData m d))

inductive Chain (B : Set (Vec T K)) (r : ℕ) : ℕ → ℕ → Prop
  | nil : Chain B r r 0
  | next {t s m k : ℕ} : Chain B r t k → Step B t s m → Chain B r m (k+1)

variable {G : Subgroup (Motion T)} {d : Data T K} {m q r s k : ℕ}

theorem Many.one (G : Subgroup (Motion T)) (d : Data T K) (m : ℕ) : Many G d m 1 :=
  ⟨Unit,inferInstance,by simp,fun _ => 1,fun _ _ _ => Subsingleton.elim _ _⟩

theorem trim_act (g : Motion T) (d : Data T K) (l : r ≤ m) :
    takeData r (act g (takeData m d)) = act g (takeData r d) := by
  rw [← act_take,take_take l]

theorem Many.doubled (p : Many G d r q) (le : r ≤ m) (h : G) (early : Fixes h.val r)
    (late : act h.val (takeData m d) ≠ takeData m d) :
    Many G d m (q * 2) := by
  obtain ⟨I,inst,a,f,inj⟩ := p
  let b : Bool → G := fun x => if x then h else 1
  have first (x : Bool) : act (b x).val (takeData r d) = takeData r d := by
    cases x
    · exact act_one _
    · exact early.record _
  have last : Function.Injective (fun x => act (b x).val (takeData m d)) := by
    intro x y eq
    cases x <;> cases y
    · rfl
    · exact False.elim (late (eq.symm.trans (act_one _)))
    · exact False.elim (late (eq.trans (act_one _)))
    · rfl
  refine ⟨I × Bool,inferInstance,by rw [Fintype.card_prod,a,Fintype.card_bool],
    fun z => f z.1 * b z.2,?_⟩
  rintro ⟨i,x⟩ ⟨j,y⟩ e
  change act ((f i).val * (b x).val) (takeData m d) =
    act ((f j).val * (b y).val) (takeData m d) at e
  have er := congrArg (takeData r) e
  rw [trim_act _ _ le,trim_act _ _ le,act_mul,act_mul,first,first] at er
  have ij := inj er
  subst j
  rw [act_mul,act_mul] at e
  have xy := last (act_injective _ e)
  rw [xy]

theorem Many.bounds (p : Many G d m q) (F : Finset (Data T K))
    (covers : ∀ g ∈ G, act g (takeData m d) ∈ F) : q ≤ F.card := by
  obtain ⟨I,inst,a,f,inj⟩ := p
  let i : I → F := fun x => ⟨_,covers _ (f x).property⟩
  have hi : Function.Injective i := fun _ _ e => inj (congrArg Subtype.val e)
  simpa only [a,Fintype.card_coe] using Fintype.card_le_of_injective i hi

variable {B : Set (Vec T K)} {w : Vec T K}

theorem FullBasis.chain (b : FullBasis B) (r k : ℕ) : ∃ m, Chain B r m k := by
  induction k with
  | zero => exact ⟨r,.nil⟩
  | succ k ih =>
    obtain ⟨t,c⟩ := ih
    obtain ⟨_,m,e⟩ := b.has_step t
    exact ⟨m,.next c e⟩

theorem Chain.exponential (c : Chain B r m k) (f : NormAt w m) (a : LocallyFull G m) :
    Many G (B,w) m (2^k) := by
  induction c with
  | nil => exact Many.one _ _ _
  | next prev e ih =>
    have le := e.left.trans e.right.le
    obtain ⟨h,mem,old,new⟩ := e.separate f a
    rw [pow_succ]
    exact (ih (f.mono le) (a.mono le)).doubled le ⟨h,mem⟩ old new

/-- A bound on a single terminal prefix, uniform in the group. -/
theorem exponential_witness (b : FullBasis B) (f : Normalized w) (k : ℕ) :
    ∃ m, ∀ G : Subgroup (Motion T), LocallyFull G m → Many G (B,w) m (2^k) := by
  obtain ⟨m,c⟩ := b.chain 0 k
  exact ⟨m,fun _ a => c.exponential (f.at_prefix m) a⟩

/-- The given pair escapes the restrictions of every finite list. -/
theorem finite_list (groups : ℕ → Subgroup (Motion T))
    (rich : ∀ n, LocallyFull (groups n) n)
    (F : Finset (Data T K)) (b : FullBasis B) (f : Normalized w) :
    ∃ m, ∃ g ∈ groups m, ∀ u ∈ F, act g (takeData m (B,w)) ≠ takeData m u := by
  classical
  obtain ⟨m,h⟩ := exponential_witness b f F.card
  have p := h _ (rich m)
  by_contra! z
  have l := p.bounds (F.image (takeData m)) (by
    intro g gh
    obtain ⟨u,v,e⟩ := z m g gh
    exact Finset.mem_image.mpr ⟨u,v,e.symm⟩)
  exact (Nat.lt_irrefl F.card) ((Nat.lt_two_pow_self (n:=F.card)).trans_le
    (l.trans Finset.card_image_le))

theorem finite_obstruction (groups : ℕ → Subgroup (Motion T))
    (rich : ∀ n, LocallyFull (groups n) n)
    (F : Finset (Data T K)) (mem : (B,w) ∈ F) (b : FullBasis B) (f : Normalized w) :
    ∃ m, ∃ g ∈ groups m, act g '' (takeData m '' (↑F : Set (Data T K))) ≠
      takeData m '' (↑F : Set (Data T K)) := by
  obtain ⟨m,g,mg,c⟩ := finite_list groups rich F b f
  refine ⟨m,g,mg,?_⟩
  intro h
  have t : act g (takeData m (B,w)) ∈ takeData m '' (↑F : Set (Data T K)) :=
    h ▸ Set.mem_image_of_mem (act g) (Set.mem_image_of_mem _ mem)
  obtain ⟨u,mu,e⟩ := t
  exact c u mu e.symm

end Symmetry

#print axioms Symmetry.Many.one
#print axioms Symmetry.trim_act
#print axioms Symmetry.Many.doubled
#print axioms Symmetry.Many.bounds
#print axioms Symmetry.FullBasis.chain
#print axioms Symmetry.Chain.exponential
#print axioms Symmetry.exponential_witness
#print axioms Symmetry.finite_list
#print axioms Symmetry.finite_obstruction
