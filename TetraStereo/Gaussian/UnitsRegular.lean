import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Polynomial.Eval.Subring

/-!
# Graviterra — finite scalar extensions of a relatively closed field

A monic factor over K of a monic k-polynomial has coefficients integral
over k. Relative closure forces those coefficients back into k. Hence a
primitive element over k has the same irreducible polynomial over K.
-/

noncomputable section
namespace Graviterra.UnitsRegular

open scoped TensorProduct
open Polynomial

variable {k K L : Type*} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem integral_product (s : Multiset L) (h : ∀ a ∈ s, IsIntegral k a) (i : ℕ) :
    IsIntegral k ((s.map (fun a => X - C a)).prod.coeff i) := by
  induction s using Multiset.induction_on generalizing i with
  | empty => simp [coeff_one, apply_ite, isIntegral_zero, isIntegral_one]
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have hs : ∀ b ∈ s, IsIntegral k b :=
      fun b hb => h b (Multiset.mem_cons_of_mem hb)
    rw [Multiset.map_cons, Multiset.prod_cons, coeff_mul]
    refine IsIntegral.sum _ fun j _ => IsIntegral.mul ?_ (ih hs _)
    simp [coeff_X, coeff_C, apply_ite (IsIntegral k), IsIntegral.sub,
      isIntegral_zero, isIntegral_one, ha]

theorem integral_divisor {p : k[X]} {q : K[X]} (hp : p.Monic) (hq : q.Monic)
    (h : q ∣ p.map (algebraMap k K)) (i : ℕ) : IsIntegral k (q.coeff i) := by
  let T := AlgebraicClosure K
  let g := algebraMap K T
  refine (isIntegral_algHom_iff (IsScalarTower.toAlgHom k K T) (RingHom.injective _)).mp ?_
  change IsIntegral k (g (q.coeff i))
  rw [← coeff_map]
  have eqn := (IsAlgClosed.splits (q.map g)).eq_prod_roots_of_monic (hq.map g)
  rw [eqn]
  apply integral_product
  intro a ha
  have hq₀ : aeval a q = 0 := by
    rw [← eval_map_algebraMap]
    exact (mem_roots (hq.map g).ne_zero).mp ha
  refine ⟨p, hp, ?_⟩
  have h₀ := aeval_eq_zero_of_dvd_aeval_eq_zero h hq₀
  rw [aeval_map_algebraMap] at h₀
  exact h₀

/-- Relative closure here is stated elementwise. -/
def Closed (k K : Type*) [Field k] [Field K] [Algebra k K] :=
  ∀ x : K, IsIntegral k x → x ∈ (algebraMap k K).range

theorem irreducible (hc : Closed k K) {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) :
    Irreducible (p.map (algebraMap k K)) := by
  let j := algebraMap k K
  have inj := Polynomial.map_injective j j.injective
  have back (q : K[X]) (hq : q.Monic) (h : q ∣ p.map j) : ∃ a : k[X], a.map j = q :=
    (Polynomial.mem_map_range j).mpr (fun i => hc _ (integral_divisor hp hq h i))
  refine (irreducible_of_monic (hp.map j)
    (fun e => hirr.ne_one (inj (e.trans (Polynomial.map_one j).symm)))).mpr ?_
  intro q r hq hr e
  obtain ⟨a, ha⟩ := back q hq ⟨r, e.symm⟩
  obtain ⟨b, hb⟩ := back r hr ⟨q, e.symm.trans (mul_comm q r)⟩
  have eq : p = a * b := inj (by rw [Polynomial.map_mul, ha, hb, e])
  rcases hirr.2 eq with h | h
  · exact Or.inl (hq.eq_one_of_isUnit (ha ▸ h.map (mapRingHom j)))
  · exact Or.inr (hr.eq_one_of_isUnit (hb ▸ h.map (mapRingHom j)))

variable [CharZero k]

theorem finite_unit (hc : Closed k K) [FiniteDimensional k L]
    (z : K ⊗[k] L) (hz : z ≠ 0) : IsUnit z := by
  let b := Field.powerBasisOfFiniteOfSeparable k L
  let j : L →ₐ[k] K ⊗[k] L := Algebra.TensorProduct.includeRight
  let p := (minpoly k b.gen).map (algebraMap k K)
  let t := j b.gen
  letI : Fact (Irreducible p) :=
    ⟨irreducible hc (minpoly.monic b.isIntegral_gen) (minpoly.irreducible b.isIntegral_gen)⟩
  have eq (q : k[X]) : j (aeval b.gen q) = aeval t (q.map (algebraMap k K)) := by
    rw [aeval_map_algebraMap]
    exact (aeval_algHom_apply j _ _).symm
  have root : aeval t p = 0 := (eq (minpoly k b.gen)).symm.trans
    (by rw [minpoly.aeval, map_zero])
  let F := AdjoinRoot.liftAlgHom p (Algebra.ofId K (K ⊗[k] L)) t root
  have inRange (w : K ⊗[k] L) : w ∈ F.range := by
    induction w using TensorProduct.induction_on with
    | zero => exact F.range.zero_mem
    | add x y hx hy => exact F.range.add_mem hx hy
    | tmul x y =>
      have hx : x ⊗ₜ[k] (1 : L) ∈ F.range := F.range.algebraMap_mem x
      have hy : j y ∈ F.range := by
        obtain ⟨q, hq⟩ := b.exists_eq_aeval' y
        rw [hq, eq]
        exact ⟨AdjoinRoot.mk p (q.map (algebraMap k K)), rfl⟩
      simpa only [j, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using F.range.mul_mem hx hy
  obtain ⟨w, hw⟩ := inRange z
  have hn : w ≠ 0 := fun h => hz (hw.symm.trans (by rw [h, map_zero]))
  exact hw ▸ (isUnit_iff_ne_zero.mpr hn).map F

#print axioms integral_divisor
#print axioms irreducible
#print axioms finite_unit

end Graviterra.UnitsRegular
end
