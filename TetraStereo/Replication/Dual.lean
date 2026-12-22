import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Strict matrix tests and their transposes

The region of nonnegative row weights that admit a negative pairing has
the same homotopy type for a matrix and its transpose. We keep these
weights unnormalized here. The next module passes to simplicial realizations.
-/
noncomputable section
namespace Replication.Dual
open Finset ContinuousMap unitInterval

variable {α β : Type*} [Fintype α] [Fintype β]

def NN (p : α → ℝ) : Prop := ∀ i, 0 ≤ p i

def tr (V : α → β → ℝ) : β → α → ℝ := fun j i => V i j

def pay (V : α → β → ℝ) (q : β → ℝ) (i : α) : ℝ := ∑ j, V i j * q j

def pair (V : α → β → ℝ) (p : α → ℝ) (q : β → ℝ) : ℝ := ∑ i, p i * pay V q i

def active (V : α → β → ℝ) (p : α → ℝ) : Prop :=
  NN p ∧ ∃ q, NN q ∧ pair V p q < 0

abbrev Region (V : α → β → ℝ) := Subtype (active V)

def response (V : α → β → ℝ) (p : α → ℝ) (j : β) : ℝ :=
  max 0 (-pay (tr V) p j)

variable {V : α → β → ℝ} {p : α → ℝ} {q : β → ℝ}

lemma pair_tr (V : α → β → ℝ) (p : α → ℝ) (q : β → ℝ) :
    pair V p q = pair (tr V) q p := by
  simp only [pair, pay, mul_sum, tr]
  rw [sum_comm]
  exact sum_congr rfl (fun j _ => sum_congr rfl fun i _ => by ac_rfl)

lemma contributing (hp : NN p) (h : pair V p q < 0) :
    ∃ i, 0 < p i ∧ pay V q i < 0 := by
  by_contra hn
  apply h.not_ge
  apply sum_nonneg
  intro i _
  rcases (hp i).eq_or_lt with hi | hi
  · rw [← hi, zero_mul]
  exact mul_nonneg hi.le (le_of_not_gt fun l => hn ⟨i, hi, l⟩)

lemma pair_neg (hp : NN p) (nonzero : ∃ i, 0 < p i)
    (win : ∀ i, 0 < p i → pay V q i < 0) : pair V p q < 0 := by
  apply sum_neg'
  · intro i _
    rcases (hp i).eq_or_lt with hi | hi
    · rw [← hi, zero_mul]
    exact (mul_neg_of_pos_of_neg hi (win i hi)).le
  obtain ⟨i, hi⟩ := nonzero
  exact ⟨i, mem_univ _, mul_neg_of_pos_of_neg hi (win i hi)⟩

omit [Fintype β] in
lemma response_nn (V : α → β → ℝ) (p : α → ℝ) : NN (response V p) :=
  fun _ => le_max_left _ _

omit [Fintype β] in
lemma response_pos {j : β} : 0 < response V p j ↔ pay (tr V) p j < 0 := by
  simp [response]

lemma response_wins (h : active V p) : pair (tr V) (response V p) p < 0 := by
  obtain ⟨q, hq, neg⟩ := h.2
  rw [pair_tr] at neg
  obtain ⟨j, _, hj⟩ := contributing hq neg
  exact pair_neg (response_nn _ _) ⟨j, response_pos.mpr hj⟩ fun _ h' => response_pos.mp h'

lemma response_active (h : active V p) : active (tr V) (response V p) :=
  ⟨response_nn _ _, p, h.1, response_wins h⟩

omit [Fintype α] in
lemma continuous_pay (V : α → β → ℝ) (i : α) : Continuous (fun q => pay V q i) :=
  continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_apply j)

omit [Fintype β] in
lemma continuous_response (V : α → β → ℝ) : Continuous (response V) :=
  continuous_pi fun j => continuous_const.max (continuous_pay (tr V) j).neg

def respond (V : α → β → ℝ) : C(Region V, Region (tr V)) :=
  ⟨fun p => ⟨response V p.1, response_active p.2⟩,
   ((continuous_response V).comp continuous_subtype_val).subtype_mk _⟩

def blend (t : I) (p r : α → ℝ) (i : α) := (1-(t:ℝ)) * p i + (t:ℝ) * r i

omit [Fintype α] in
lemma blend_nn {r : α → ℝ} (hp : NN p) (hr : NN r) (t : I) :
    NN (blend t p r) :=
  fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (hp i))
    (mul_nonneg t.2.1 (hr i))

lemma blend_pair {r : α → ℝ} (hp : pair V p q < 0)
    (hr : pair V r q < 0) (t : I) : pair V (blend t p r) q < 0 := by
  have e : pair V (blend t p r) q = (1-(t:ℝ)) * pair V p q + (t:ℝ) * pair V r q := by
    simp only [pair, blend, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  rw [e]
  rcases t.2.1.eq_or_lt with h | h
  · simp [← h, hp]
  exact add_neg_of_nonpos_of_neg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.2.2) hp.le) (mul_neg_of_pos_of_neg h hr)

omit [Fintype α] in
lemma straight {X : Type*} [TopologicalSpace X] {s : (α → ℝ) → Prop}
    (f g : C(X, Subtype s)) (h : ∀ x t, s (blend t (f x).1 (g x).1)) :
    f.Homotopic g := by
  refine ⟨{ toFun := fun p => ⟨_, h p.2 p.1⟩
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have ct : Continuous (fun p : I × X => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    have cf : Continuous (fun p : I × X => (f p.2).1 i) := (continuous_apply i).comp (continuous_subtype_val.comp (f.continuous.comp continuous_snd))
    have cg : Continuous (fun p : I × X => (g p.2).1 i) := (continuous_apply i).comp (continuous_subtype_val.comp (g.continuous.comp continuous_snd))
    exact ((continuous_const.sub ct).mul cf).add (ct.mul cg)
  · intro x
    apply Subtype.ext
    funext i
    simp [blend]
  · intro x
    apply Subtype.ext
    funext i
    simp [blend]

lemma respond_twice (V : α → β → ℝ) :
    ((respond (tr V)).comp (respond V)).Homotopic (ContinuousMap.id (Region V)) := by
  apply straight
  intro p t
  have h := response_active p.2
  have h' : pair V p.1 (response V p.1) < 0 := by rw [pair_tr]; exact response_wins p.2
  exact ⟨blend_nn (response_nn _ _) p.2.1 t, response V p.1, h.1,
    blend_pair (response_wins h) h' t⟩

def region_equiv (V : α → β → ℝ) : Region V ≃ₕ Region (tr V) where
  toFun := respond V
  invFun := respond (tr V)
  left_inv := respond_twice V
  right_inv := respond_twice (tr V)

#print axioms region_equiv

end Replication.Dual
