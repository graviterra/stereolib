import TetraStereo.Combinatorics.FourLawSZShiftSymmetry
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Prime.Factorial

/-! Free slots for six-offset readings.  We take the affine-invariant sum
directly in a polynomial ring over the prime field.  Perturbing the free
coefficients by distinct powers of a formal variable separates all the roots
before specializing back to any prescribed coefficients. -/

namespace TetraStereo.Four.Midpoint.Free
open Finset Polynomial
noncomputable section

variable {p m n j : ℕ} [Fact p.Prime] {X Y : Finset (ZMod p)} {u : ZMod p}

theorem choose_ne (hj : j ≤ n) (hn : n < p) :
    (n.choose j : ZMod p) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  intro h
  apply hn.not_ge
  apply (Fact.out : p.Prime).dvd_factorial.mp
  rw [← Nat.choose_mul_factorial_mul_factorial hj]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _

section
variable {R I J : Type} [CommRing R] [IsDomain R] [Fintype J]

/-- Extract any coefficient of two weighted power sums from more values than
the degree. The extra binomial factor is cancelled after specialization. -/
theorem extract (A B : Finset I) (a b w : I → R) (r : J → R) (inj : Function.Injective r)
    (many : n < Fintype.card J)
    (same : ∀ k, (∑ z ∈ A, (a z*r k + b z)^n * w z) =
      ∑ z ∈ B, (a z*r k + b z)^n * w z)
    (hj : j ≤ n) :
    (∑ z ∈ A, a z^j*b z^(n-j)*w z) * (n.choose j : R) =
    (∑ z ∈ B, a z^j*b z^(n-j)*w z) * (n.choose j : R) := by
  let e (T : Finset I) (i : ℕ) := (∑ z ∈ T, a z^i*b z^(n-i)*w z) * (n.choose i : R)
  let P := ∑ i ∈ range (n+1), Polynomial.C (e A i-e B i) * Polynomial.X^i
  have ev (T : Finset I) (s : R) :
      (∑ i ∈ range (n+1), e T i * s^i) = ∑ z ∈ T, (a z*s+b z)^n * w z := by
    simp only [e,add_pow,sum_mul,mul_pow]
    rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun i _ => by ring
  have zero : P = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero P inj
    · intro k
      simp only [P,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X,sub_mul,sum_sub_distrib,
        ev,same,sub_self]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ ?_) many
    intro i hi
    apply le_trans natDegree_mul_le
    simpa using Nat.le_of_lt_succ (mem_range.mp hi)
  have h := congrArg (fun g : Polynomial R => g.coeff j) zero
  simp only [P,finset_sum_coeff,coeff_C_mul_X_pow,coeff_zero] at h
  have mem : j ∈ range (n+1) := mem_range.mpr (Nat.lt_succ_of_le hj)
  exact sub_eq_zero.mp (by simpa [mem] using h : e A j - e B j = 0)

end

abbrev K (p : ℕ) := Polynomial (ZMod p)

def perturb (w : Fin m → ZMod p) (i : Fin m) : K p :=
  Polynomial.C (w i) + Polynomial.X^(i.val+1)

def rootsFor (u : ZMod p) (w : Fin m → ZMod p) (k : Fin m → Fin (orderOf u)) : K p :=
  -(∑ i, Polynomial.C (u^(k i).val) * perturb w i)

theorem roots_inj (u : ZMod p) (w : Fin m → ZMod p) : Function.Injective (rootsFor u w) := by
  have pick (k : Fin m → Fin (orderOf u)) (j : Fin m) :
      (rootsFor u w k).coeff (j.val+1) = -(u^(k j).val) := by
    simp only [rootsFor,coeff_neg,finset_sum_coeff,perturb,coeff_C_mul,coeff_add,coeff_C,
      coeff_X_pow,Nat.succ.injEq,← Fin.ext_iff]
    simp
  intro k l e
  funext i
  apply Fin.ext
  apply pow_injOn_Iio_orderOf (x := u) (k i).isLt (l i).isLt
  apply neg_injective
  rw [← pick,← pick,e]

theorem free_slots (A B : Finset (Six (ZMod p))) (a w : Six (ZMod p) → ZMod p)
    (b : Six (ZMod p) → K p) (u : ZMod p) (v : Fin m → ZMod p)
    (many : n < (orderOf u)^m) (hn : n < p) (hj : j ≤ n)
    (same : ∀ k : Fin m → Fin (orderOf u),
      (∑ z ∈ A, (Polynomial.C (a z)*rootsFor u v k + b z)^n * Polynomial.C (w z)) =
       ∑ z ∈ B, (Polynomial.C (a z)*rootsFor u v k + b z)^n * Polynomial.C (w z)) :
    (∑ z ∈ A, a z^j*(eval 0 (b z))^(n-j)*w z) =
    ∑ z ∈ B, a z^j*(eval 0 (b z))^(n-j)*w z := by
  have h := extract A B (fun z => Polynomial.C (a z)) b (fun z => Polynomial.C (w z))
    _ (roots_inj u v) (by simpa using many : n < _) same hj
  have e := congrArg (evalRingHom (0 : ZMod p)) h
  simp only [map_mul,map_natCast,map_sum,map_pow,coe_evalRingHom,eval_C] at e
  exact mul_right_cancel₀ (choose_ne hj hn) e

theorem fixed_pow (sym : dilate u X = X) (i : ℕ) : dilate (u^i) X = X := by
  induction i with
  | zero => simp [dilate]
  | succ i ih =>
    rw [pow_succ',show dilate (u*u^i) X = dilate u (dilate (u^i) X) by
      simp [dilate,image_image,Function.comp_def,mul_assoc],ih,sym]

theorem rescale (nu : u ≠ 0) (sym : dilate u X = X) (i : ℕ)
    {R : Type*} [AddCommMonoid R] (f : ZMod p → R) :
    (∑ z ∈ X, f (u^i*z)) = ∑ z ∈ X, f z := by
  have inj : Function.Injective (u^i * ·) := fun _ _ h => mul_left_cancel₀ (pow_ne_zero _ nu) h
  have e := sum_image (s := X) (f := f) inj.injOn
  rw [show X.image (u^i * ·) = X from fixed_pow sym i] at e
  exact e.symm

theorem size_ne (cen : Centered X Y) : (X.card : ZMod p) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact fun d => by have := Nat.le_of_dvd cen.nonempty d; have := cen.bound; omega

end
end TetraStereo.Four.Midpoint.Free
