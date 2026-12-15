import RestrictionGroups

/-!
# Recording the witnesses in finite coordinates

A coordinate system on a prefix is an enumeration of each of its rows.
Relabelling the coordinates by a motion preserves the encoded family
exactly when the motion preserves the family itself. A final scalar
code need only be one-to-one on the actual tables.
-/

namespace Symmetry

variable {T : Cells} {K : Type} [Field K] {n : ℕ} {Q : ℕ → Type}

abbrev Frame (T : Cells) (Q : ℕ → Type) (n : ℕ) :=
  ∀ j : Fin n, Q j.val ≃ T.Point j.val

abbrev Entries (K : Type) (Q : ℕ → Type) (n : ℕ) :=
  ∀ j : Fin n, Q j.val → K

abbrev EntryData (K : Type) (Q : ℕ → Type) (n : ℕ) :=
  Set (Entries K Q n) × Entries K Q n

namespace Frame

def moved (a : Frame T Q n) (g : Motion T) : Frame T Q n :=
  fun j => (a j).trans (g j.val)

def encode (a : Frame T Q n) (x : Vec T K) : Entries K Q n :=
  fun j q => x j.val (a j q)

def decode (a : Frame T Q n) (x : Entries K Q n) : Vec T K :=
  fun j t => if h : j < n then x ⟨j,h⟩ ((a ⟨j,h⟩).symm t) else 0

def record (a : Frame T Q n) (d : Data T K) : EntryData K Q n :=
  (encode a '' d.1,encode a d.2)

def recover (a : Frame T Q n) (d : EntryData K Q n) : Data T K :=
  (decode a '' d.1,decode a d.2)

def table (a : Frame T Q n) (F : Set (Data T K)) : Set (EntryData K Q n) :=
  record a '' (takeData n '' F)

variable (a : Frame T Q n) (g : Motion T) (F : Set (Data T K))

theorem decode_encode {x : Vec T K} (h : Before n x) :
    decode a (encode a x) = x := by
  funext j t
  by_cases k : j < n
  · simp [encode,decode,k]
  · simp [decode,k,h j (not_lt.mp k)]

theorem recover_record (d : Data T K) :
    recover a (record a (takeData n d)) = takeData n d := by
  apply Prod.ext
  · change decode a '' (encode a '' (takeData n d).1) = (takeData n d).1
    ext x
    constructor
    · rintro ⟨_,⟨y,h,rfl⟩,rfl⟩
      rw [decode_encode a h.2]
      exact h
    · intro h
      exact ⟨_,⟨x,h,rfl⟩,decode_encode a h.2⟩
  · refine decode_encode a (x:=cut n d.2) ?_
    intro j k t
    simp [cut,not_lt.mpr k]

theorem recover_table :
    recover a '' table a F = takeData n '' F := by
  unfold table
  rw [Set.image_image,Set.image_image]
  simp only [Function.comp_def,recover_record]

omit [Field K] in
theorem encode_push (x : Vec T K) :
    encode (moved a g) (push g x) = encode a x := by
  funext j q
  exact push_apply g x j.val (a j q)

omit [Field K] in
theorem record_act (d : Data T K) :
    record (moved a g) (act g d) = record a d := by
  apply Prod.ext
  · change encode (moved a g) '' (push g '' d.1) = encode a '' d.1
    rw [Set.image_image]
    simp only [Function.comp_def,encode_push]
  · exact encode_push _ _ _

theorem same_table :
    table (moved a g) F = table a F ↔
      act g '' (takeData n '' F) = takeData n '' F := by
  have z : act g '' (takeData n '' F) = takeData n '' (act g '' F) := by
    rw [Set.image_image,Set.image_image]
    simp only [Function.comp_def,act_take]
  have h : table (moved a g) (act g '' F) = table a F := by
    unfold table
    rw [← z,Set.image_image]
    simp only [Function.comp_def,record_act]
  constructor
  · intro e
    rw [z,← recover_table (moved a g),← recover_table (moved a g) F,h,e]
  · intro e
    unfold table at h
    rw [← z,e] at h
    exact h

theorem same_label {L : Type} (code : Set (EntryData K Q n) → L)
    (inj : Set.InjOn code (Set.range (fun b : Frame T Q n => table b F))) :
    code (table (moved a g) F) = code (table a F) ↔
      act g '' (takeData n '' F) = takeData n '' F := by
  rw [← same_table a]
  exact ⟨inj ⟨_,rfl⟩ ⟨_,rfl⟩,congrArg code⟩

end Frame

/-- Representatives in the original terminal group, with distinct
records in every coordinate system at once. -/
theorem System.quantitative (P : System) {B : Set (Vec P.tower.cells K)}
    {w : Vec P.tower.cells K} {r k : ℕ} (c : Chain B r n k) (f : NormAt w n) :
    ∃ (I : Type) (_ : Fintype I), Fintype.card I = 2^k ∧
      ∃ p : I → P.G n, ∀ (Q : ℕ → Type) (a : Frame P.tower.cells Q n),
        Function.Injective (fun j => Frame.record a
          (act (P.diagonal n (p j)) (takeData n (B,w)))) := by
  obtain ⟨I,inst,h,u,inj⟩ := P.tower.growth c f
  have lift : ∀ i, ∃ g : P.G n, P.diagonal n g = (u i).val :=
    fun i => (u i).property
  choose p hp using lift
  refine ⟨I,inst,h,p,?_⟩
  intro Q a i j e
  have d := congrArg (Frame.recover a) e
  change Frame.recover a (Frame.record a (act (P.diagonal n (p i)) (takeData n (B,w)))) =
    Frame.recover a (Frame.record a (act (P.diagonal n (p j)) (takeData n (B,w)))) at d
  rw [act_take,act_take,Frame.recover_record,Frame.recover_record,
    ← act_take,← act_take,hp i,hp j] at d
  exact inj d

theorem System.separating_table (P : System) {B : Set (Vec P.tower.cells K)}
    {w : Vec P.tower.cells K} (F : Finset (Data P.tower.cells K))
    (h : (B,w) ∈ F) (b : FullBasis B) (f : Normalized w) :
    ∃ m, ∃ g : P.G m, ∀ (Q : ℕ → Type) (a : Frame P.tower.cells Q m),
      Frame.table (Frame.moved a (P.diagonal m g)) (↑F : Set (Data P.tower.cells K)) ≠
        Frame.table a (↑F : Set (Data P.tower.cells K)) := by
  obtain ⟨m,g,z⟩ := P.obstruction F h b f
  exact ⟨m,g,fun _ a e => z ((Frame.same_table a _ _).mp e)⟩

end Symmetry

#print axioms Symmetry.Frame.decode_encode
#print axioms Symmetry.Frame.recover_record
#print axioms Symmetry.Frame.recover_table
#print axioms Symmetry.Frame.encode_push
#print axioms Symmetry.Frame.record_act
#print axioms Symmetry.Frame.same_table
#print axioms Symmetry.Frame.same_label
#print axioms Symmetry.System.quantitative
#print axioms Symmetry.System.separating_table
