import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Graviterra — the generic fibre of a reduced rational map

A transcendental value has exactly d preimages and all of them are
transcendental. This supplies the branch count in DEGREE §2 without any
separability hypothesis on the rational map beyond characteristic zero.
-/

noncomputable section
namespace Graviterra.Quant
open Polynomial Function

variable {B K : Type*} [Field B] [Field K] [Algebra B K] {p q : B[X]} {u r : K}

/-- A reduced, nonconstant presentation by two polynomials over the old field. -/
structure Reduced (p q : B[X]) : Prop where
  coprime : IsCoprime p q
  num : p ≠ 0
  den : q ≠ 0
  positive : 0 < max p.natDegree q.natDegree

def fibre (p q : B[X]) (u : K) : K[X] :=
  p.map (algebraMap B K) - C u * q.map (algebraMap B K)

theorem fibre_eval :
    (fibre p q u).eval r = aeval r p - u * aeval r q := by
  rw [fibre,eval_sub,eval_mul,eval_C,eval_map_algebraMap,eval_map_algebraMap]

theorem Reduced.degree (red : Reduced p q) (hu : Transcendental B u) :
    (fibre p q u).natDegree = max p.natDegree q.natDegree := by
  let d := max p.natDegree q.natDegree
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold fibre
    refine (natDegree_sub_le _ _).trans (max_le_max (natDegree_map _).le
      ((natDegree_C_mul_le _ _).trans_eq (natDegree_map _)))
  · rw [fibre,coeff_sub,coeff_C_mul,coeff_map,coeff_map]
    intro bad
    have eq : algebraMap B K (p.coeff d) = u * algebraMap B K (q.coeff d) :=
      sub_eq_zero.mp bad
    by_cases hq : q.coeff d = 0
    · rw [hq,map_zero,mul_zero] at eq
      have hp : p.coeff d = 0 := (_root_.map_eq_zero_iff _ (algebraMap B K).injective).mp eq
      rcases le_total p.natDegree q.natDegree with h|h
      · have hd : d = q.natDegree := max_eq_right h
        rw [hd,coeff_natDegree] at hq
        exact leadingCoeff_ne_zero.mpr red.den hq
      · have hd : d = p.natDegree := max_eq_left h
        rw [hd,coeff_natDegree] at hp
        exact leadingCoeff_ne_zero.mpr red.num hp
    · have he : u = algebraMap B K (p.coeff d / q.coeff d) := by
        rw [map_div₀,eq,mul_div_cancel_right₀ _ ((_root_.map_eq_zero_iff _ (algebraMap B K).injective).not.mpr hq)]
      apply hu
      rw [he]
      exact isAlgebraic_algebraMap _

theorem Reduced.branch (red : Reduced p q) (hu : Transcendental B u)
    (h : (fibre p q u).eval r = 0) :
    Transcendental B r ∧ aeval r q ≠ 0 ∧ aeval r p / aeval r q = u := by
  rw [fibre_eval,sub_eq_zero] at h
  have hq : aeval r q ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at h
    exact (aeval_ne_zero_of_isCoprime red.coprime r).elim (· h) (· hz)
  have he := (div_eq_iff hq).mpr h
  refine ⟨?_,hq,he⟩
  intro hr
  have ha (f : B[X]) : IsIntegral B (aeval r f) :=
    .of_mem_of_fg _ hr.isIntegral.fg_adjoin_singleton _ (aeval_mem_adjoin_singleton _ _)
  apply hu
  rw [← he,div_eq_mul_inv]
  exact ((ha p).mul (ha q).inv).isAlgebraic

variable [CharZero B]

private theorem degree_zero_of_dvd_derivative (h : p ∣ p.derivative) : p.natDegree = 0 := by
  by_cases hz : p.derivative = 0
  · exact natDegree_eq_zero_of_derivative_eq_zero hz
  by_contra hn
  exact (natDegree_derivative_lt hn).not_ge (natDegree_le_of_dvd h hz)

theorem Reduced.wronskian (red : Reduced p q) :
    p.derivative * q - p * q.derivative ≠ 0 := by
  intro e
  have eq := sub_eq_zero.mp e
  have lp : p ∣ p.derivative := red.coprime.dvd_of_dvd_mul_right (by rw [eq]; exact dvd_mul_right ..)
  have lq : q ∣ q.derivative := red.coprime.symm.dvd_of_dvd_mul_left (by
    rw [← eq]; exact dvd_mul_left ..)
  have hd := red.positive
  rw [degree_zero_of_dvd_derivative lp,degree_zero_of_dvd_derivative lq,max_self] at hd
  exact lt_irrefl _ hd

variable [IsAlgClosed K]

theorem Reduced.simple (red : Reduced p q) (hu : Transcendental B u) :
    (fibre p q u).Separable := by
  rw [separable_def,isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K]
  intro r
  change (fibre p q u).eval r ≠ 0 ∨ (fibre p q u).derivative.eval r ≠ 0
  apply or_iff_not_imp_left.mpr
  intro hr
  have h := not_not.mp hr
  have ht := (red.branch hu h).1
  rw [fibre_eval,sub_eq_zero] at h
  intro hd
  rw [fibre,map_sub,derivative_C_mul,derivative_map,derivative_map,eval_sub,eval_mul,
    eval_C,eval_map_algebraMap,eval_map_algebraMap,sub_eq_zero] at hd
  apply red.wronskian
  apply (transcendental_iff.mp ht)
  rw [map_sub,map_mul,map_mul,h,hd,sub_eq_zero,mul_assoc,mul_assoc,mul_comm (aeval r q)]

/-- An enumeration with no repetitions, exhausting the fibre. -/
theorem Reduced.branches (red : Reduced p q) (hu : Transcendental B u) :
    ∃ t : Fin (max p.natDegree q.natDegree) → K, Injective t ∧
      (∀ i, Transcendental B (t i) ∧ aeval (t i) q ≠ 0 ∧
        aeval (t i) p / aeval (t i) q = u) ∧
      ∀ v, (fibre p q u).eval v = 0 → ∃ i, t i = v := by
  classical
  have card : Fintype.card ((fibre p q u).rootSet K) = max p.natDegree q.natDegree :=
    (card_rootSet_eq_natDegree (red.simple hu) (IsAlgClosed.splits _)).trans (red.degree hu)
  let e := (Fintype.equivFinOfCardEq card).symm
  refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective,?_,?_⟩
  · intro i
    exact red.branch hu (aeval_eq_zero_of_mem_rootSet (e i).property)
  · intro v hv
    have hn : fibre p q u ≠ 0 := by
      intro hz
      have hd := red.degree hu
      rw [hz,natDegree_zero] at hd
      exact red.positive.ne hd
    have hm : v ∈ (fibre p q u).rootSet K := mem_rootSet.mpr ⟨hn,hv⟩
    obtain ⟨i,hi⟩ := e.surjective ⟨v,hm⟩
    exact ⟨i,congrArg Subtype.val hi⟩

#print axioms Reduced.degree
#print axioms Reduced.branch
#print axioms Reduced.wronskian
#print axioms Reduced.simple
#print axioms Reduced.branches

end Graviterra.Quant
end
