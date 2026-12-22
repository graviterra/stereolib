import TetraStereo.Replication.GraphTables
import TetraStereo.Replication.GraphSort

/-!
# The optimal margin from path counts

The normalization hypothesis in this module isolates the graph argument
from the optimization over arbitrary finite probe sets. The ordering,
its legal score table, its integer word and its probability distribution
are chosen before the competing experiment.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
open scoped Classical

universe u v
variable {I : Type u} [Fintype I]

private theorem div_total {J : Type*} [Fintype J] (a : J → ℝ) (c : ℝ) :
    (∑ j, a j) / c = ∑ j, a j / c := by
  simp only [div_eq_mul_inv, sum_mul]

def Cheapest (G : Graph I) (f : I → ℕ) : Prop :=
  Function.Injective f ∧ ∀ t : I → ℕ, Function.Injective t →
    ∑ i, paths G f i ≤ ∑ i, paths G t i

/-- Natural path counts admit a minimum even with unbounded rank labels. -/
theorem exists_cheapest (G : Graph I) : ∃ f, Cheapest G f := by
  let P := fun n : ℕ => ∃ f : I → ℕ, Function.Injective f ∧ ∑ i, paths G f i = n
  have hex : ∃ n, P n := by
    let e := Fintype.equivFin I
    exact ⟨_,fun i => (e i).val,fun _ _ h => e.injective (Fin.ext h),rfl⟩
  obtain ⟨f,hf,he⟩ := Nat.find_spec hex
  refine ⟨f,hf,fun t ht => ?_⟩
  rw [he]
  exact Nat.find_min' hex ⟨t,ht,rfl⟩

/-- Every ordered gain table gives exactly one net unit on each row. -/
theorem unit_totals (G : Graph I) (f : I → ℕ) (i : I) :
    ∑ j, gains (ordered G f) i j * (paths G f j : ℝ) = 1 := by
  rw [gains_sum (ordered G f) (fun j => (paths G f j : ℝ))]
  have he := congrFun (paths_fixed G f) i
  unfold step at he
  linarith

/-- The same word is componentwise least among all strict wins on this table. -/
theorem least_word (G : Graph I) (f : I → ℕ) (w : I → ℕ)
    (hw : ∀ i, 0 < ∑ j, gains (ordered G f) i j * (w j : ℝ)) :
    ∀ i, paths G f i ≤ w i := by
  intro i
  induction i using (measure f).wf.induction with
  | h i ih =>
    have hrow := hw i
    rw [gains_sum (ordered G f) (fun j => (w j : ℝ)), sub_pos] at hrow
    have hlt : (∑ j, if f j < f i then G.q i j * w j else 0) < w i := by
      simp only [ordered, ite_mul, zero_mul] at hrow
      exact_mod_cast hrow
    rw [paths, add_comm]
    apply Nat.succ_le_of_lt
    refine lt_of_le_of_lt (sum_le_sum ?_) hlt
    intro j _
    by_cases e : f j < f i
    · rw [dif_pos e, if_pos e]
      exact Nat.mul_le_mul_left _ (ih j e)
    · simp [e]

def weight (G : Graph I) (f : I → ℕ) : ℝ := ∑ i, (paths G f i : ℝ)

def frequency (G : Graph I) (f : I → ℕ) (i : I) : ℝ :=
  (paths G f i : ℝ) / weight G f

theorem weight_pos [Nonempty I] (G : Graph I) (f : I → ℕ) : 0 < weight G f := by
  apply sum_pos _ univ_nonempty
  intro i _
  have hi : 0 < paths G f i := by rw [paths]; omega
  exact_mod_cast hi

theorem probability [Nonempty I] (G : Graph I) (f : I → ℕ) :
    frequency G f ∈ stdSimplex ℝ I := by
  refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) (weight_pos G f).le, ?_⟩
  simp only [frequency, ← div_total]
  exact div_self (weight_pos G f).ne'

theorem normalized_totals (G : Graph I) (f : I → ℕ) (i : I) :
    ∑ j, gains (ordered G f) i j * frequency G f j = 1 / weight G f := by
  simp only [frequency, ← mul_div_assoc, ← div_total, unit_totals]

/-- A single order certifies the optimum against all finite legal tables.
The shortest-word conclusion concerns only the indicated attaining table. -/
structure Optimal (G : Graph I) (f : I → ℕ) : Prop where
  cheapest : Cheapest G f
  positive : 0 < weight G f
  legal : Legal G (gains (ordered G f))
  word : ∀ i, ∑ j, gains (ordered G f) i j * (paths G f j : ℝ) = 1
  least : ∀ w : I → ℕ, (∀ i, 0 < ∑ j, gains (ordered G f) i j * (w j : ℝ)) →
    ∀ i, paths G f i ≤ w i
  simplex : frequency G f ∈ stdSimplex ℝ I
  attains : ∀ i, ∑ j, gains (ordered G f) i j * frequency G f j = 1 / weight G f
  upper : ∀ {J : Type v} [Fintype J] (g : I → J → ℝ), Legal G g →
    ∀ p ∈ stdSimplex ℝ J, ∀ δ : ℝ, (∀ i, δ ≤ ∑ j, g i j * p j) → δ ≤ 1 / weight G f

/-- Convert the graph reduction into an attained upper bound on every
continuous margin, with no a priori bound on the number of probes. -/
theorem optimum [Nonempty I] (G : Graph I)
    (normal : ∀ (L : I → I → ℝ) (x : I → ℝ), Form G L → 0 ≤ x → step L x ≤ x →
      ∃ t : I → ℕ, Function.Injective t ∧ (∑ i, (paths G t i:ℝ)) ≤ ∑ i, x i) :
    ∃ f, Optimal.{u,v} G f := by
  obtain ⟨f,hf⟩ := exists_cheapest G
  refine ⟨f,hf,weight_pos G f,legal_gains (order_form G f hf.1),
    unit_totals G f, least_word G f, probability G f, normalized_totals G f, ?_⟩
  intro J _ g hg p hp δ hw
  rcases le_or_gt δ 0 with h|h
  · exact h.trans (div_nonneg zero_le_one (weight_pos G f).le)
  let u := fun j => p j / δ
  have hu : 0 ≤ u := fun j => div_nonneg (hp.1 j) h.le
  have hw' (i : I) : 1 ≤ ∑ j, g i j * u j := by
    simp only [u, ← mul_div_assoc, ← div_total]
    exact (one_le_div h).mpr (hw i)
  obtain ⟨L,x,hL,hx,hs,hcost⟩ := reduce_table G g hg u hu hw'
  obtain ⟨t,ht,hbound⟩ := normal L x hL hx hs
  have cheap : weight G f ≤ weight G t := by
    unfold weight
    exact_mod_cast hf.2 t ht
  have total : ∑ j, u j = 1 / δ := by simp only [u, ← div_total, hp.2]
  have bound := cheap.trans (hbound.trans (hcost.trans_eq total))
  apply (le_div_iff₀ (weight_pos G f)).mpr
  rw [mul_comm]
  exact (le_div_iff₀ h).mp bound

#print axioms exists_cheapest
#print axioms unit_totals
#print axioms least_word
#print axioms probability
#print axioms normalized_totals
#print axioms optimum
end Replication.GraphMargin
