import Normalization
import Towers

/-!
# The two filtered spaces and the first use of their bases

The local argument takes bases of the displayed spaces as inputs. This
module checks that they are covered by the filtered-space hypothesis
and derives the witness pair. The set theory in which such a hypothesis
is asserted is external to these statements.
-/

namespace Symmetry

open Module Submodule

def FilteredSpace (K V : Type) [Field K] [AddCommGroup V] [Module K V] : Prop :=
  ∃ p : ℕ → Submodule K V, Monotone p ∧
    (∀ n, FiniteDimensional K (p n)) ∧ (⨆ n, p n) = ⊤

def FilteredBases (K : Type) [Field K] : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module K V],
    FilteredSpace K V → ∃ I : Type, Nonempty (Basis I K V)

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem FilteredSpace.quotient (h : FilteredSpace K V) (L : Submodule K V) :
    FilteredSpace K (V ⧸ L) := by
  obtain ⟨p,mono,fin,all⟩ := h
  refine ⟨fun n => (p n).map L.mkQ,fun _ _ l => map_mono (mono l),?_,?_⟩
  · intro n
    letI := fin n
    exact Module.Finite.map (p n) L.mkQ
  · rw [← Submodule.map_iSup,all,Submodule.map_top,Submodule.range_mkQ]

abbrev Ground (T : Cells) (K : Type) [Field K] := ⨆ n, stage T K n

theorem filtered_ground (T : Cells) (K : Type) [Field K] :
    FilteredSpace K (Ground T K) := by
  let V := Ground T K
  let p (n : ℕ) := (stage T K n).comap V.subtype
  have mono : Monotone p := fun _ _ l => comap_mono (stage_mono l)
  refine ⟨p,mono,?_,?_⟩
  · intro n
    letI := stage_finite T K n
    let f : p n →ₗ[K] stage T K n :=
      { toFun := fun x => ⟨x.val.val,x.property⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine FiniteDimensional.of_injective f ?_
    intro a b h
    have k : (f a).val = (f b).val := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext k)
  · apply top_unique
    intro x _
    have h : x.val ∈ ⨆ n, stage T K n := x.property
    rw [mem_iSup_of_directed _ stage_mono.directed_le] at h
    obtain ⟨n,h⟩ := h
    exact le_iSup p n (show x ∈ p n from h)

theorem filtered_free (T : Cells) (K : Type) [Field K] :
    FilteredSpace K (Free T K) := by
  let points (n : ℕ) := {x : Free T K | ∃ j < n, ∃ t : T.Point j, x = atom (T:=T) K j t}
  let p (n : ℕ) := span K (points n)
  have mono : Monotone p := by
    intro n m l
    apply span_mono
    rintro x ⟨j,h,t,e⟩
    exact ⟨j,h.trans_le l,t,e⟩
  refine ⟨p,mono,?_,?_⟩
  · intro n
    apply Module.Finite.iff_fg.mpr
    apply fg_span
    let a : (Σ j : Fin n, T.Point j.val) → Free T K :=
      fun i => atom (T:=T) K i.fst.val i.snd
    apply (Set.finite_range a).subset
    rintro x ⟨j,l,t,rfl⟩
    exact ⟨⟨⟨j,l⟩,t⟩,rfl⟩
  · apply top_unique
    intro x hx
    clear hx
    induction x using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add _ _ h k => exact add_mem h k
    | single a b =>
      obtain ⟨j,t⟩ := a
      have m : atom (T:=T) K j t ∈ p (j+1) :=
        subset_span ⟨j,Nat.lt_succ_self _,t,rfl⟩
      have i : b • atom (T:=T) K j t ∈ ⨆ n, p n :=
        smul_mem _ b (le_iSup p (j+1) m)
      simpa [atom,Finsupp.smul_single] using i

variable {T : Cells}

theorem basis_set {I : Type} (b : Basis I K (Ground T K)) :
    FullBasis (Set.range ((Ground T K).subtype ∘ b)) := by
  constructor
  · have l := b.linearIndependent.map' (Ground T K).subtype
      (LinearMap.ker_eq_bot.mpr (Ground T K).subtype_injective)
    exact (linearIndepOn_range_iff l.injective id).mpr l
  · rw [Set.range_comp,span_image,b.span_eq,map_subtype_top]

theorem witnesses_of_bases {I J : Type} (a : Basis I K (Ground T K))
    (b : Basis J K (Free T K ⧸ relations (independent_cells T K))) :
    ∃ B : Set (Vec T K), FullBasis B ∧
      ∃ f : Free T K →ₗ[K] K, Normalized (weights f) :=
  ⟨_,basis_set a,normalized_functional b⟩

theorem filtered_witnesses (T : Cells) (h : FilteredBases K) :
    ∃ B : Set (Vec T K), FullBasis B ∧
      ∃ f : Free T K →ₗ[K] K, Normalized (weights f) := by
  obtain ⟨_,⟨a⟩⟩ := h _ (filtered_ground T K)
  obtain ⟨_,⟨b⟩⟩ :=
    h _ ((filtered_free T K).quotient (relations (independent_cells T K)))
  exact witnesses_of_bases a b

theorem Tower.witnesses (P : Tower) (h : FilteredBases K) :
    ∃ B : Set (Vec P.cells K), ∃ f : Free P.cells K →ₗ[K] K,
      FullBasis B ∧ Normalized (weights f) ∧
      ∀ k : ℕ, ∃ n, Many (P.groups n) (B,weights f) n (2^k) := by
  obtain ⟨B,b,f,a⟩ := filtered_witnesses P.cells h
  exact ⟨B,f,b,a,P.exponential b a⟩

end Symmetry

#print axioms Symmetry.FilteredSpace.quotient
#print axioms Symmetry.filtered_ground
#print axioms Symmetry.filtered_free
#print axioms Symmetry.basis_set
#print axioms Symmetry.witnesses_of_bases
#print axioms Symmetry.filtered_witnesses
#print axioms Symmetry.Tower.witnesses
