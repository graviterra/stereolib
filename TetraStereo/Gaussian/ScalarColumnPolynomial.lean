import TetraStereo.Gaussian.ScalarColumnRecurrence
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Graviterra — algebraic dependence forces failure by degree plus one

A monic polynomial gives a concrete old recurrence with no Gaussian
simplicity assumption. For that recurrence the first-coordinate
experiment at the scalar returns rank one. Its full input rank is
the polynomial degree. These are ranks of actual arithmetic labels.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable Polynomial
variable {S : Hat.System} {D : Old (Space S)} {E : Type} [Field E]
  {c : E} {B : Subfield E} {d : ℕ}

def Recurs (B : Subfield E) (c : E) (b : Fin d → B) :=
  ∑ i, (b i).val * c ^ i.val = c ^ d

theorem monic_recurrence (p : B[X]) (hm : p.Monic) (h : aeval c p = 0) :
    Recurs B c (fun i : Fin p.natDegree => - p.coeff i) := by
  rw [aeval_eq_sum_range,Finset.sum_range_succ,hm.coeff_natDegree,one_smul] at h
  rw [← Fin.sum_univ_eq_sum_range] at h
  change ∑ i : Fin p.natDegree, (↑(-p.coeff i) : E) * c ^ i.val = c ^ p.natDegree
  simp only [Subfield.coe_neg,neg_mul,Finset.sum_neg_distrib]
  simp only [Algebra.smul_def] at h
  exact (eq_neg_of_add_eq_zero_right h).symm

theorem min_recurrence (ha : IsAlgebraic B c) :
    ∃ b : Fin (minpoly B c).natDegree → B, Recurs B c b :=
  ⟨_,monic_recurrence _ (minpoly.monic (isAlgebraic_iff_isIntegral.mp ha)) (minpoly.aeval _ _)⟩

variable (f : E →+* AddMonoid.End (Space S)) {b : Fin d → B}

def coeffMaps (f : E →+* AddMonoid.End (Space S)) (b : Fin d → B) :=
  fun i => (f (b i).val : Space S →+ Space S)

def atVector (x : Space S) : E →+ Space S where
  toFun a := f a x
  map_zero' := by rw [_root_.map_zero]; rfl
  map_add' := by intro a b; rw [map_add]; rfl

theorem eqn_column (h : Recurs B c b) (x : Unit → Space S) :
    (fun p : Index d Unit => f (c ^ p.1.val) (x p.2)) ∈ list (f c) (equation (coeffMaps f b)) := by
  constructor
  · have e := congrArg (atVector f (x ())) h
    rw [map_sum] at e
    simp only [atVector,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_mul] at e
    exact e
  apply (res_zero _ _ _ _).mpr
  intro p
  change f (c ^ (p.1.val+1)) (x p.2) = f c (f (c ^ p.1.val) (x p.2))
  rw [pow_succ',map_mul]
  rfl

theorem first_full (h : Recurs B c b) :
    response (equation (coeffMaps f b)) prev next first (f c) = univ := by
  apply eq_univ_of_forall
  intro x
  refine ⟨_,eqn_column f h x,?_⟩
  funext j
  change f (c ^ 0) (x j) = x j
  rw [pow_zero,map_one]
  rfl

theorem unit_test (h : Recurs B c b) :
    score (ranked S) (equation (coeffMaps f b)) prev next first (f c) = 1 := by
  rw [score,first_full f h,(ranks S).whole,Fintype.card_unit,Nat.cast_one]

theorem unit_column (h : Recurs B c b)
    (hc : (ambient S).alg.has (ScalarTerms.graph (f c)))
    (hp : (ambient S).alg.has (equation (coeffMaps f b))) :
    rank (list (f c) (equation (coeffMaps f b))) = 1 := by
  have e : rank (list (f c) (equation (coeffMaps f b))) =
      rank (response (equation (coeffMaps f b)) prev next first (f c)) := by
    apply select_rank (ranks S) (labeled hc hp)
    intro v hv he
    rw [← as_column hv,he]
    funext p
    change (f c)^[p.1.val] 0 = 0
    exact Function.iterate_fixed (f c).map_zero _
  exact e.trans (unit_test f h)

#print axioms monic_recurrence
#print axioms min_recurrence
#print axioms eqn_column
#print axioms first_full
#print axioms unit_test
#print axioms unit_column

end Graviterra.ScalarIteration
end
