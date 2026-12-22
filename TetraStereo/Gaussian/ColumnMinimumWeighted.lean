import TetraStereo.Gaussian.ColumnMinimumLimits

/-!
# Graviterra — the weighted intersection objective

The coefficient of the old rank is unrestricted. A finite family of
arithmetic targets with nonnegative weights gives a bounded-below,
chain-continuous submodular objective. It admits a greatest minimizer
in the actual old arity.
-/

noncomputable section
namespace Graviterra.ColumnMinimum
open Hat Set Primary.Minimum Filter Topology
variable {S : Hat.System} {I J : Type} [Fintype I] [Fintype J]
  {A : Arity S I} {P Q B : Set (I → Space S)}

def value (u : ℝ) (b : J → ℝ) (W : J → Set (I → Space S)) (P : Set (I → Space S)) :=
  u * rank P - ∑ j, b j * rank (P ∩ W j)

omit [Fintype J] in
lemma super (hp : Named P) (hq : Named Q) (hb : Named B) :
    rank (P ∩ B) + rank (Q ∩ B) ≤ rank (join P Q ∩ B) + rank (P ∩ Q ∩ B) := by
  rw [← modular (cap hp hb) (cap hq hb)]
  have e : P ∩ B ∩ (Q ∩ B) = P ∩ Q ∩ B := by
    ext x
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,⟨h.1.2,h.2⟩⟩⟩
  rw [e]
  refine add_le_add ?_ le_rfl
  apply mono (sum (cap hp hb) (cap hq hb)) (cap (sum hp hq) hb)
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact ⟨⟨x,hx.1,y,hy.1,rfl⟩,add hb hx.2 hy.2⟩

variable (u : ℝ) (b : J → ℝ) (W : J → Set (I → Space S))
  (hb : ∀ j, 0 ≤ b j) (hw : ∀ j, Named (W j))

omit [Fintype I] in
include hb in
lemma compare {R Z : Set (I → Space S)}
    (mass : rank P + rank Q = rank R + rank Z)
    (h : ∀ j, rank (R ∩ W j) + rank (Z ∩ W j) ≤ rank (P ∩ W j) + rank (Q ∩ W j)) :
    value u b W P + value u b W Q ≤ value u b W R + value u b W Z := by
  have e : ∑ j, b j * rank (R ∩ W j) + ∑ j, b j * rank (Z ∩ W j) ≤
      ∑ j, b j * rank (P ∩ W j) + ∑ j, b j * rank (Q ∩ W j) := by
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun j _ => ?_)
    rw [← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (h j) (hb j)
  unfold value
  linarith only [e,congrArg (u * ·) mass]

include hb hw in
lemma combine (hp : Named P) (hq : Named Q) :
    value u b W (join P Q) + value u b W (P ∩ Q) ≤ value u b W P + value u b W Q :=
  compare u b W hb (modular hp hq) (fun j => super hp hq (hw j))

include hw in
theorem continuous : ContinuousOrder (fun x : Cell A => value u b W x.val) := by
  constructor
  · intro s hs
    exact ((Cell.continuous_size.up s hs).const_mul u).sub
      (tendsto_finset_sum _ fun j _ => ((Cell.continuous_contact (hw j)).up s hs).const_mul (b j))
  intro s hs
  exact ((Cell.continuous_size.down s hs).const_mul u).sub
    (tendsto_finset_sum _ fun j _ => ((Cell.continuous_contact (hw j)).down s hs).const_mul (b j))

include hb hw in
theorem bounded : BddBelow (range (fun x : Cell A => value u b W x.val)) := by
  let M := rank (univ : Set (I → Space S))
  refine ⟨min u 0 * M - ∑ j, b j * rank (W j),?_⟩
  rintro _ ⟨x,rfl⟩
  apply sub_le_sub
  · have le : rank x.val ≤ M := mono x.named (A.named A.full) (subset_univ _)
    exact (mul_le_mul_of_nonpos_left le (min_le_right u 0)).trans
      (mul_le_mul_of_nonneg_right (min_le_left u 0) (nonneg x.named))
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (mono (cap x.named (hw j)) (hw j) inter_subset_right) (hb j)

include hb hw in
theorem largest (A : Arity S I) :
    ∃ P, A.has P ∧ (∀ Q, A.has Q → value u b W P ≤ value u b W Q) ∧
      ∀ Q, A.has Q → value u b W Q ≤ value u b W P → Q ⊆ P := by
  have sub (x y : Cell A) :
      value u b W (x ⊔ y).val + value u b W (x ⊓ y).val ≤
        value u b W x.val + value u b W y.val := by
    rw [Cell.sup_val,Cell.inf_val]
    exact combine u b W hb hw x.named y.named
  obtain ⟨z,minimal,maximum⟩ := greatest _ Cell.size Cell.strict_size
    (bounded u b W hb hw) (continuous u b W hw) sub
  exact ⟨_,z.old,fun Q h => minimal ⟨Q,h⟩,fun Q h e => maximum ⟨Q,h⟩ e⟩

end Graviterra.ColumnMinimum

#print axioms Graviterra.ColumnMinimum.combine
#print axioms Graviterra.ColumnMinimum.continuous
#print axioms Graviterra.ColumnMinimum.largest
