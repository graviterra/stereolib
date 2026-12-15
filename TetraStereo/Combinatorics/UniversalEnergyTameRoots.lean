import TetraStereo.Combinatorics.UniversalEnergyTame

/-!
# Counting definable local minimum values

For a formula with one varying real name, sum the formal degrees of
its atomic differences in that name. The sum bounds the number of
points of any countable set described by the formula on an open set.
The bound can be computed from syntax alone, uniformly in the other
real coordinates. It counts each written comparison once, without
first distributing Boolean connectives over each other.
-/
namespace TetraStereo.Combinatorics.Universal.Energy
open Set Filter
open scoped Topology

variable {α : Type} [DecidableEq α] (i : α)

/-- Formal degree in one chosen scalar. Cancellation may lower it. -/
def scalarDegree : Expr α → ℕ
  | .var j => if j = i then 1 else 0
  | .rat _ => 0
  | .add a b | .sub a b => max (scalarDegree a) (scalarDegree b)
  | .mul a b => scalarDegree a + scalarDegree b

def cutBound : Formula α → ℕ
  | .top | .bot => 0
  | .lt a b | .le a b | .eq a b => scalarDegree i (.sub a b)
  | .and f g | .or f g => cutBound f + cutBound g
  | .not f => cutBound f

variable (ρ : α → ℝ)

theorem degree_bound (e : Expr α) :
    (UP.spec ρ (expand i e)).natDegree ≤ scalarDegree i e := by
  induction e with
  | var j =>
    by_cases h : j = i <;> simp [expand,scalarDegree,h]
  | rat q => exact UP.natDegree_spec_le ρ [.rat q]
  | add a b l r =>
    rw [expand,UP.spec_plus]
    exact Polynomial.natDegree_add_le_of_le l r
  | sub a b l r =>
    rw [expand,UP.spec_minus]
    exact Polynomial.natDegree_sub_le_of_le l r
  | mul a b l r =>
    rw [expand,UP.spec_times]
    exact Polynomial.natDegree_mul_le_of_le l r

/-- Include root multiplicities. Identically zero comparisons have no
cuts, since the polynomial roots multiset of zero is empty. -/
noncomputable def cuts : Formula α → Multiset ℝ
  | .top | .bot => 0
  | .eq a b | .lt a b | .le a b => (UP.spec ρ (expand i (.sub a b))).roots
  | .and f g | .or f g => cuts f + cuts g
  | .not f => cuts f

theorem cuts_card (f : Formula α) : (cuts i ρ f).card ≤ cutBound i f := by
  induction f with
  | top | bot => exact le_rfl
  | eq a b | le a b | lt a b =>
    exact (Polynomial.card_roots' _).trans (degree_bound i ρ (.sub a b))
  | and f g hf hg | or f g hf hg =>
    rw [cuts,Multiset.card_add]
    exact Nat.add_le_add hf hg
  | not _ h => exact h

private theorem atom_stable (a b : Expr α) (x : ℝ)
    (h : x ∉ (UP.spec ρ (expand i (.sub a b))).roots) :
    ∀ᶠ y in 𝓝 x, sign (a.eval (Function.update ρ i y) - b.eval (Function.update ρ i y)) =
      sign (a.eval (Function.update ρ i x) - b.eval (Function.update ρ i x)) := by
  let p := UP.spec ρ (expand i (.sub a b))
  have e : ∀ᶠ y in 𝓝 x, sign (p.eval y) = sign (p.eval x) := by
    by_cases hp : p = 0
    · simp [hp]
    exact UniversalIndex.sign_near p x (fun hz => h ((Polynomial.mem_roots hp).mpr hz))
  simpa only [p,eval_expand,Expr.eval] using e

theorem stable_off_cuts (f : Formula α) (x : ℝ) (h : x ∉ cuts i ρ f) :
    ∀ᶠ y in 𝓝 x, f.Holds (Function.update ρ i y) ↔ f.Holds (Function.update ρ i x) := by
  induction f with
  | top | bot => simp
  | eq a b | le a b | lt a b =>
    filter_upwards [atom_stable i ρ a b x h] with y hy
    apply holds_of_signs
    intro t ht
    simp only [tests,rows,atomRows,if_true,List.mem_flatten,List.mem_map] at ht
    obtain ⟨_,⟨k,_,rfl⟩,hk⟩ := ht
    obtain rfl := List.mem_singleton.mp hk
    simpa only [eval_expand,Expr.eval] using hy
  | and f g hf hg | or f g hf hg =>
    rw [cuts,Multiset.mem_add,not_or] at h
    filter_upwards [hf h.1,hg h.2] with y a b
    simp only [Formula.Holds,a,b]
  | not f hf =>
    filter_upwards [hf h] with y hy
    exact not_congr hy

/-- The nonzero specialized atom polynomials furnish a finite list of
all possible isolated values. No root separation estimates are needed. -/
theorem countable_slice_subset {S U : Set ℝ} (hs : S.Countable) (hu : IsOpen U)
    (f : Formula α) (h : ∀ r ∈ U, r ∈ S ↔ f.Holds (Function.update ρ i r)) :
    S ∩ U ⊆ {x | x ∈ cuts i ρ f} := by
  rintro x ⟨hx,hxu⟩
  by_contra hn
  have ev : ∀ᶠ y in 𝓝 x, y ∈ S := by
    filter_upwards [hu.mem_nhds hxu,stable_off_cuts i ρ f x hn] with y hy he
    exact (h y hy).mpr (he.mpr ((h x hxu).mp hx))
  obtain ⟨O,hO,ho,hxo⟩ := mem_nhds_iff.mp ev
  obtain ⟨y,hy,hyo⟩ := (hs.dense_compl ℝ).exists_mem_open ho ⟨_,hxo⟩
  exact hy (hO hyo)

theorem countable_slice_bound {S U : Set ℝ} (hs : S.Countable) (hu : IsOpen U)
    (f : Formula α) (h : ∀ r ∈ U, r ∈ S ↔ f.Holds (Function.update ρ i r)) :
    (S ∩ U).Finite ∧ (S ∩ U).ncard ≤ cutBound i f := by
  classical
  have sub : S ∩ U ⊆ ((cuts i ρ f).toFinset : Set ℝ) := by
    intro x hx
    exact Multiset.mem_toFinset.mpr (countable_slice_subset i ρ hs hu f h hx)
  refine ⟨(Finset.finite_toSet _).subset sub, (ncard_le_ncard sub).trans ?_⟩
  rw [ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans (cuts_card i ρ f)

theorem minValues_bound {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    (K : Set X) (d : X → ℝ) (f : Formula α)
    (h : ∀ r, 0 < r → (r ∈ minValues K d ↔ f.Holds (Function.update ρ i r))) :
    (minValues K d ∩ Ioi 0).Finite ∧ (minValues K d ∩ Ioi 0).ncard ≤ cutBound i f :=
  countable_slice_bound i ρ (minValues_countable K d) isOpen_Ioi f h

assert_kernel_only degree_bound
assert_kernel_only cuts_card
assert_kernel_only stable_off_cuts
assert_kernel_only countable_slice_subset
assert_kernel_only countable_slice_bound
assert_kernel_only minValues_bound

end TetraStereo.Combinatorics.Universal.Energy
