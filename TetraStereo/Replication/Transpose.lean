import TetraStereo.Replication.Dual

/-!
# Homotopy invariance of the strict comparison complex under transposition

A point of the geometric realization is a probability vector p. Its
positive support must be simultaneously strictly negative on one
nonnegative combination of the columns. The support is nonempty, so
the combination is automatically nonzero.
-/
noncomputable section
namespace Replication.Dual
open Finset ContinuousMap unitInterval

variable {α β : Type*} [Fintype α] [Fintype β]

def face (V : α → β → ℝ) (p : α → ℝ) : Prop :=
  NN p ∧ ∑ i, p i = 1 ∧ ∃ q, NN q ∧ ∀ i, 0 < p i → pay V q i < 0

abbrev Realization (V : α → β → ℝ) := Subtype (face V)

variable {V : α → β → ℝ} {p r : α → ℝ}

lemma face_active (hp : face V p) : active V p := by
  obtain ⟨nn, norm, q, nq, wins⟩ := hp
  have h : ∃ i, 0 < p i := by
    by_contra no
    have le : ∑ i, p i ≤ 0 :=
      sum_nonpos (fun i _ => le_of_not_gt fun pos => no ⟨i, pos⟩)
    rw [norm] at le
    exact one_pos.not_ge le
  exact ⟨nn, q, nq, pair_neg nn h wins⟩

def raw (V : α → β → ℝ) (p : α → ℝ) (i : α) :=
  p i * response (tr V) (response V p) i

def trim (V : α → β → ℝ) (p : α → ℝ) (i : α) :=
  raw V p i / ∑ j, raw V p j

lemma raw_nn (V : α → β → ℝ) (hp : NN p) : NN (raw V p) :=
  fun i => mul_nonneg (hp i) (response_nn _ _ i)

lemma denominator (h : active V p) : 0 < ∑ j, raw V p j := by
  have neg : pair V p (response V p) < 0 := by
    rw [pair_tr]
    exact response_wins h
  obtain ⟨i, pi', hi⟩ := contributing h.1 neg
  exact sum_pos' (fun j _ => raw_nn V h.1 j)
    ⟨i, mem_univ _, mul_pos pi' (response_pos.mpr hi)⟩

lemma trim_nn (h : active V p) : NN (trim V p) :=
  fun i => div_nonneg (raw_nn _ h.1 i) (denominator h).le

lemma trim_sum (h : active V p) : ∑ i, trim V p i = 1 := by
  unfold trim
  simp only [div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ (denominator h).ne'

lemma trim_support (h : active V p) {i : α} (hi : 0 < trim V p i) :
    0 < p i ∧ pay V (response V p) i < 0 := by
  have hm := (lt_div_iff₀ (denominator h)).mp hi
  rw [zero_mul] at hm
  have hn := response_nn (tr V) (response V p) i
  exact ⟨lt_of_not_ge fun he =>
    hm.not_ge (mul_nonpos_of_nonpos_of_nonneg he hn),
    response_pos.mp (lt_of_not_ge fun he =>
      hm.not_ge (mul_nonpos_of_nonneg_of_nonpos (h.1 i) he))⟩

lemma trim_face (h : active V p) : face V (trim V p) :=
  ⟨trim_nn h, trim_sum h, response V p, response_nn _ _,
    fun _ hi => (trim_support h hi).2⟩

lemma continuous_raw (V : α → β → ℝ) (i : α) : Continuous (fun p => raw V p i) :=
  (continuous_apply i).mul ((continuous_apply i).comp
    ((continuous_response (tr V)).comp (continuous_response V)))

def forget (V : α → β → ℝ) : C(Realization V, Region V) :=
  ⟨fun p => ⟨p.1, face_active p.2⟩, continuous_subtype_val.subtype_mk _⟩

def restrictSupport (V : α → β → ℝ) : C(Region V, Realization V) where
  toFun := fun p => ⟨trim V p.1, trim_face p.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have hr (j : α) : Continuous (fun p : Region V => raw V p.1 j) :=
      (continuous_raw V j).comp continuous_subtype_val
    exact (hr i).div (continuous_finset_sum _ fun j _ => hr j) (fun p => (denominator p.2).ne')

lemma blend_active (h : active V p) (t : I) : active V (blend t (trim V p) p) := by
  have hq := response_nn V p
  have a : pair V p (response V p) < 0 := by rw [pair_tr]; exact response_wins h
  have b : pair V (trim V p) (response V p) < 0 := by
    obtain ⟨j, hj, neg⟩ := contributing h.1 a
    have pos : 0 < trim V p j :=
      div_pos (mul_pos hj (response_pos.mpr neg)) (denominator h)
    exact pair_neg (trim_nn h) ⟨j, pos⟩ fun _ hi => (trim_support h hi).2
  exact ⟨blend_nn (trim_nn h) h.1 t, response V p, hq, blend_pair b a t⟩

lemma blend_face (h : face V p) (t : I) : face V (blend t (trim V p) p) := by
  have act := face_active h
  obtain ⟨nn, norm, q, nq, wins⟩ := h
  refine ⟨blend_nn (trim_nn act) nn t, ?_, q, nq, ?_⟩
  · simp only [blend, sum_add_distrib, ← mul_sum, trim_sum act, norm, mul_one, sub_add_cancel]
  · intro i hi
    apply wins
    by_contra hn
    have he := le_antisymm (le_of_not_gt hn) (nn i)
    simp [blend, trim, raw, he] at hi

def face_equiv (V : α → β → ℝ) : Realization V ≃ₕ Region V where
  toFun := forget V
  invFun := restrictSupport V
  left_inv := straight _ _ (fun p => blend_face p.2)
  right_inv := straight _ _ (fun p => blend_active p.2)

/-- The complex of sets of rows that one nonnegative direction can beat
has the same homotopy type as the corresponding complex on columns. -/
def transpose_equiv (V : α → β → ℝ) : Realization V ≃ₕ Realization (tr V) :=
  ((face_equiv V).trans (region_equiv V)).trans (face_equiv (tr V)).symm

#print axioms face_equiv
#print axioms transpose_equiv

end Replication.Dual
