import TetraStereo.Gaussian.QuantDegree
import TetraStereo.Gaussian.QuantRoots
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Graviterra — sharp rational degree from one independent pair

The d distinct Cauchy evaluation points can all be translates of x. Hence
the field needs only x and one independent value u, even for unbounded d.
It suffices to preserve agreement rank under each of the two coordinate
shifts separately. Totality only enters at x.
-/

noncomputable section
namespace Graviterra.Quant
open Polynomial ScalarPacking ScalarCauchy ScalarDegree Function

variable {B K W : Type*} [Field B] [Field K] [Algebra B K]
  [AddCommGroup W] [Module K W] {d h : ℕ} {x u : K} {p q : B[X]}

def coefficients (K : Type*) [Field K] [Algebra B K] (d : ℕ) (p : B[X]) :
    Fin (d+1) → K := fun i => algebraMap B K (p.coeff i)

theorem value_coefficients (hp : p.natDegree ≤ d) (x : K) :
    value (coefficients K d p) x = aeval x p := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hp), ← Fin.sum_univ_eq_sum_range]
  simp only [value,coefficients,Algebra.smul_def]

theorem transc_translate (hx : Transcendental B x) (i : ℕ) :
    Transcendental B (x + i) := by
  intro bad
  have h := bad.isIntegral.sub (isAlgebraic_nat (R := B) (A := K) i).isIntegral
  rw [add_sub_cancel_right] at h
  exact hx h.isAlgebraic

/-- All shifted comparisons avoid the same fibre. -/
theorem outside (hu : Transcendental (IntermediateField.adjoin B {x}) u)
    (i : ℕ) (p q : B[X]) : u ≠ aeval (x+i) p / aeval (x+i) q := by
  let F := IntermediateField.adjoin B {x}
  have hxi : x + i ∈ F := F.add_mem (IntermediateField.mem_adjoin_simple_self B x)
    (F.natCast_mem i)
  have eval_mem (f : B[X]) : aeval (x+i) f ∈ F := by
    have le : Algebra.adjoin B {x+i} ≤ F.toSubalgebra :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr hxi)
    exact le (aeval_mem_adjoin_singleton _ _)
  intro he
  have hm : u ∈ F := he ▸ F.div_mem (eval_mem p) (eval_mem q)
  exact hu (isAlgebraic_algebraMap (R := F) (A := K) (⟨u,hm⟩ : F))

variable (D : Geometry K W) (old : Label K W h → Prop)

/-- The geometric inputs are independent of the chosen rational map.
Only the two axes of the pair's translation grid are used. -/
structure Specialization (B : Type*) [Field B] [Algebra B K] (x u : K) : Prop where
  good : ∀ L, old L → ∀ y, Transcendental B y → D.good (response L y)
  rank : ∀ L, old L → ∀ y, Transcendental B y → D.dim (response L y) = D.dim (response L x)
  unary : ∀ L, old L → ∀ y, Transcendental B y → ∀ p q : B[X],
    D.U.dim (slice (aeval y p / aeval y q) (response L y)) =
    D.U.dim (slice (aeval x p / aeval x q) (response L x))
  shiftInput : ∀ L, old L → ∀ i : ℕ,
    D.U.dim (slice u (response L (x+i))) = D.U.dim (slice u (response L x))
  shiftSlope : ∀ L, old L → ∀ j : ℕ,
    D.U.dim (slice (u+j) (response L x)) = D.U.dim (slice u (response L x))
  pool : ∀ L, old L → ∀ (n : ℕ) (s t : Fin n → K), ∃ R : Ranks L u s t,
    Budget L u s t R h ∧ ∀ r, R.unary (agreement L u r) = D.U.dim (slice u (response L r))

variable {D old} [CharZero K] [CharZero B] [IsAlgClosed K]
  (S : Specialization D old B x u) (hx : Transcendental B x)
  (hu : Transcendental (IntermediateField.adjoin B {x}) u) (red : Reduced p q)
include S hx hu red

theorem Specialization.trials {L : Label K W h} (ol : old L) :
    Nonempty (Trials D L (max p.natDegree q.natDegree) x (aeval x p / aeval x q)) := by
  obtain ⟨t,ht,bt,_⟩ := red.branches (hu.of_tower_top B)
  let n := max p.natDegree q.natDegree
  let s : Fin n → K := fun i => x + (i.val : K)
  have hs (i : Fin n) : Transcendental B (s i) := transc_translate hx i.val
  obtain ⟨R,hr,compat⟩ := S.pool L ol n s t
  refine ⟨{
    u := u
    t := t
    s := s
    ht := ht
    hs := fun i j e => Fin.ext (Nat.cast_injective (add_left_cancel e : (i.val : K) = j.val))
    apart := ?_
    ranks := R
    budget := hr
    compat := compat
    good := S.good L ol x hx
    near := ?_
    at_s := fun i => ⟨S.good L ol _ (hs i), S.rank L ol _ (hs i)⟩
    other := fun i => ⟨_, outside hu i.val p q, S.unary L ol _ (hs i) p q⟩
    b := D.U.dim (slice u (response L x))
    far := fun i => S.shiftInput L ol i.val
    c := fun j => u + (j : K)
    hc := fun i j e => Nat.cast_injective (add_left_cancel e : (i : K) = j)
    start := by simp
    translates := S.shiftSlope L ol
  }⟩
  · intro i j e
    apply outside hu i.val p q
    change u = aeval (s i) p / aeval (s i) q
    rw [e,(bt j).2.2]
  · intro j
    have h := S.unary L ol (t j) (bt j).1 p q
    rwa [(bt j).2.2] at h

/-- A direct bridge from reduced polynomials over B to the optimization theorem. -/
theorem Specialization.problem
    (comparison : Comparison D old (coefficients K (max p.natDegree q.natDegree) p)
      (coefficients K (max p.natDegree q.natDegree) q)) :
    Problem D old x (coefficients K (max p.natDegree q.natDegree) p)
      (coefficients K (max p.natDegree q.natDegree) q) := by
  refine ⟨red.positive,?_,?_,comparison,?_⟩
  · rw [value_coefficients (le_max_left _ _)]
    exact fun he => red.num (transcendental_iff.mp hx p he)
  · rw [value_coefficients (le_max_right _ _)]
    exact fun he => red.den (transcendental_iff.mp hx q he)
  · intro L ol
    rw [slope,value_coefficients (le_max_left _ _),value_coefficients (le_max_right _ _)]
    exact S.trials hx hu red ol

/-- DEGREE (1), (2), and the precise cost threshold for the rational graph. -/
theorem Specialization.rational
    (comparison : Comparison D old (coefficients K (max p.natDegree q.natDegree) p)
      (coefficients K (max p.natDegree q.natDegree) q)) :
    let n := max p.natDegree q.natDegree
    let a := aeval x p / aeval x q
    IsLeast (distances D old x a) (1 - min 1 ((h : ℝ) / n)) ∧
    IsLeast (errors D old x a) (1 - min 1 ((h : ℝ) / n)) ∧
    (∀ b : ℝ, 0 ≤ b → b ≤ 2 → IsLeast (fixedDistances D old x a b)
      (1 - min (min b (2-b)) ((h : ℝ) / n))) ∧
    ((∃ L, old L ∧ response L x = (a • (LinearMap.id : Module.End K W)).graph) ↔ n ≤ h) := by
  have P := S.problem hx hu red comparison
  have H := And.intro P.sharp_degree.1
    (And.intro P.sharp_degree.2 (And.intro P.fixed_sharp P.exact_graph))
  rw [slope,value_coefficients (le_max_left _ _),value_coefficients (le_max_right _ _)] at H
  exact H

#print axioms value_coefficients
#print axioms transc_translate
#print axioms outside
#print axioms Specialization.trials
#print axioms Specialization.problem
#print axioms Specialization.rational

end Graviterra.Quant
end
