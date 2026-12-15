import CellVectors

/-!
# A normalized functional from a basis of one quotient

The quotient identifies all the indicator vectors with a common
nonzero image. A single coordinate of that image works simultaneously
on every cell. No basis-extension theorem is invoked.
-/

namespace Symmetry

open Module Submodule

variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
    {v : I → V}

noncomputable def evaluation (p : LinearIndependent K v) :
    span K (Set.range v) →ₗ[K] K :=
  (Basis.span p).constr K (fun _ => (1:K))

theorem evaluation_one (p : LinearIndependent K v) (i : I) :
    evaluation p (Basis.span p i) = 1 :=
  Basis.constr_basis _ _ _ _

noncomputable def relations (p : LinearIndependent K v) : Submodule K V :=
  (LinearMap.ker (evaluation p)).map (span K (Set.range v)).subtype

theorem common_image (p : LinearIndependent K v) (i j : I) :
    (relations p).mkQ (v i) = (relations p).mkQ (v j) := by
  rw [mkQ_apply,mkQ_apply,Submodule.Quotient.eq]
  refine ⟨Basis.span p i - Basis.span p j,?_,?_⟩
  · change evaluation p (Basis.span p i - Basis.span p j) = 0
    rw [map_sub,evaluation_one,evaluation_one,sub_self]
  · rw [map_sub,subtype_apply,subtype_apply,Basis.span_apply,Basis.span_apply]

theorem common_ne_zero (p : LinearIndependent K v) (i : I) :
    (relations p).mkQ (v i) ≠ 0 := by
  intro h
  rw [mkQ_apply,Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨x,hx,e⟩ := h
  have eq : x = Basis.span p i := by
    apply Subtype.ext
    rw [Basis.span_apply]
    exact e
  change evaluation p x = 0 at hx
  rw [eq,evaluation_one] at hx
  exact one_ne_zero hx

theorem coordinate_nonzero {J : Type} (b : Basis J K V) {y : V} (n : y ≠ 0) :
    ∃ j, b.coord j y ≠ 0 := by
  by_contra! h
  apply n
  rw [b.ext_elem_iff]
  intro i
  rw [map_zero,Finsupp.zero_apply]
  exact h i

theorem from_quotient {J : Type} (p : LinearIndependent K v)
    (b : Basis J K (V ⧸ relations p)) (i : I) :
    ∃ f : V →ₗ[K] K, ∀ j, f (v j) = 1 := by
  obtain ⟨a,h⟩ := coordinate_nonzero b (common_ne_zero p i)
  let f := (b.coord a).comp (relations p).mkQ
  refine ⟨(f (v i))⁻¹ • f,?_⟩
  intro j
  have eq : f (v j) = f (v i) := congrArg (b.coord a) (common_image p j i)
  rw [LinearMap.smul_apply,eq,smul_eq_mul]
  exact inv_mul_cancel₀ h

noncomputable def weights {T : Cells} (f : Free T K →ₗ[K] K) : Vec T K :=
  fun j t => f (atom (T:=T) K j t)

theorem normalized_iff {T : Cells} (f : Free T K →ₗ[K] K) :
    Normalized (weights f) ↔ ∀ i : CellIndex T, f (indicator K i) = 1 := by
  constructor
  · intro h i
    obtain ⟨j,t,rfl⟩ := has_name i
    unfold indicator
    rw [map_sum]
    exact h j t
  · intro h j t
    specialize h (namedCell T j t)
    unfold indicator at h
    rw [map_sum] at h
    exact h

theorem normalized_functional {T : Cells} {J : Type}
    (b : Basis J K (Free T K ⧸ relations (independent_cells T K))) :
    ∃ f : Free T K →ₗ[K] K, Normalized (weights f) := by
  obtain ⟨t,_,_,_⟩ := T.pair 0
  obtain ⟨f,a⟩ := from_quotient (independent_cells T K) b (namedCell T 0 t)
  exact ⟨f,(normalized_iff f).mpr a⟩

end Symmetry

#print axioms Symmetry.evaluation_one
#print axioms Symmetry.common_image
#print axioms Symmetry.common_ne_zero
#print axioms Symmetry.coordinate_nonzero
#print axioms Symmetry.from_quotient
#print axioms Symmetry.normalized_iff
#print axioms Symmetry.normalized_functional
