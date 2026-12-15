import TetraStereo.KernelOnly
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Fintype.BigOperators

/-! # Three binary sites are determined up to simultaneous complement

For an ordered triangle translated through a finite abelian group,
the three lag counts determine the joint histogram of its two signs
relative to the first site. The lags may coincide. A fourth site can
distinguish sequences that agree on every such triangle.
-/
namespace TetraStereo.Combinatorics.Universal.Mode

variable {I : Type} [AddCommGroup I] [Fintype I]

def lagSign (s : I → Bool) (a i : I) := s i ^^ s (i+a)

def lagCount (s : I → Bool) (a : I) := ∑ i, (lagSign s a i).toNat

def pairCount (s : I → Bool) (a b : I) (x y : Bool) :=
  ∑ i, if lagSign s a i = x ∧ lagSign s b i = y then 1 else 0

def mismatch (n h : ℕ) (x : Bool) := if x then n - h else h

private theorem mismatches (s : I → Bool) (a : I) (x : Bool) :
    mismatch (Fintype.card I) (lagCount s a) x = ∑ i, (lagSign s a i ^^ x).toNat := by
  cases x with
  | false => simp [mismatch,lagCount]
  | true =>
    have one (u : Bool) : (u ^^ true).toNat + u.toNat = 1 := by cases u <;> decide
    have e : (∑ i, (lagSign s a i ^^ true).toNat) + lagCount s a = Fintype.card I := by
      simp only [lagCount,← Finset.sum_add_distrib,one]
      simp
    simp only [mismatch,↓reduceIte]
    omega

private theorem third (s : I → Bool) (a b : I) (x y : Bool) :
    mismatch (Fintype.card I) (lagCount s (b-a)) (x ^^ y) =
      ∑ i, ((lagSign s a i ^^ x) ^^ (lagSign s b i ^^ y)).toNat := by
  have cancel (u v w r t : Bool) :
      ((v ^^ w) ^^ (r ^^ t)) = (((u ^^ v) ^^ r) ^^ ((u ^^ w) ^^ t)) := by decide +revert
  rw [mismatches,← Equiv.sum_comp (Equiv.addRight a)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change ((s (i+a) ^^ s (i+a+(b-a))) ^^ (x ^^ y)).toNat = _
  rw [add_assoc,add_sub_cancel]
  exact congrArg Bool.toNat (cancel (s i) _ _ x y)

theorem triangle_counts (s : I → Bool) (a b : I) (x y : Bool) :
    2 * pairCount s a b x y + mismatch (Fintype.card I) (lagCount s a) x +
      mismatch (Fintype.card I) (lagCount s b) y +
      mismatch (Fintype.card I) (lagCount s (b-a)) (x ^^ y) = 2 * Fintype.card I := by
  have point (u v r t : Bool) :
      2 * (if u = r ∧ v = t then 1 else 0) + (u ^^ r).toNat + (v ^^ t).toNat +
        ((u ^^ r) ^^ (v ^^ t)).toNat = 2 := by decide +revert
  rw [third s a b x y,mismatches,mismatches]
  simp only [pairCount,Finset.mul_sum,← Finset.sum_add_distrib,point]
  simp [mul_comm]

theorem pairCount_eq_of_three {s t : I → Bool} {a b : I}
    (ha : lagCount s a = lagCount t a) (hb : lagCount s b = lagCount t b)
    (hab : lagCount s (b-a) = lagCount t (b-a)) (x y : Bool) :
    pairCount s a b x y = pairCount t a b x y := by
  have e := triangle_counts s a b x y
  rw [ha,hb,hab] at e
  have g := triangle_counts t a b x y
  omega

theorem pairCount_eq {s t : I → Bool} (h : lagCount s = lagCount t) (a b : I) (x y : Bool) :
    pairCount s a b x y = pairCount t a b x y :=
  pairCount_eq_of_three (congrFun h a) (congrFun h b) (congrFun h _) x y

private theorem pair_sum {A : Type*} [AddCommMonoid A] (s : I → Bool) (a b : I)
    (f : Bool → Bool → A) :
    (∑ i, f (lagSign s a i) (lagSign s b i)) =
    ∑ x, ∑ y, pairCount s a b x y • f x y := by
  simp only [Fintype.sum_bool,pairCount,Finset.sum_smul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  cases lagSign s a i <;> cases lagSign s b i <;> simp

theorem pair_sum_eq {A : Type*} [AddCommMonoid A] {s t : I → Bool}
    (h : lagCount s = lagCount t) (a b : I) (f : Bool → Bool → A) :
    (∑ i, f (lagSign s a i) (lagSign s b i)) = ∑ i, f (lagSign t a i) (lagSign t b i) := by
  simp only [pair_sum,pairCount_eq h]

theorem pair_histogram_eq {A : Type*} [DecidableEq A] {s t : I → Bool}
    (h : lagCount s = lagCount t) (a b : I) (f : Bool → Bool → A) (z : A) :
    (∑ i, if f (lagSign s a i) (lagSign s b i) = z then 1 else 0) =
      ∑ i, if f (lagSign t a i) (lagSign t b i) = z then 1 else 0 :=
  pair_sum_eq h a b (fun x y => if f x y = z then 1 else 0)

def fourCount (s : I → Bool) (a b c : I) :=
  ∑ i, if s i = s (i+a) ∧ s i = s (i+b) ∧ s i = s (i+c) then 1 else 0

def first12 (i : Fin 12) := decide (i = 0 ∨ i = 1 ∨ i = 4 ∨ i = 6)
def second12 (i : Fin 12) := decide (i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 7)

theorem lags12 : lagCount first12 = lagCount second12 := by
  apply funext
  decide +kernel

theorem four12 : fourCount first12 1 2 3 = 2 ∧ fourCount second12 1 2 3 = 1 := by
  decide +kernel

theorem triangle_four_separation :
    (∀ (a b : Fin 12) (x y : Bool), pairCount first12 a b x y = pairCount second12 a b x y) ∧
      fourCount first12 1 2 3 ≠ fourCount second12 1 2 3 := by
  exact ⟨pairCount_eq lags12,by rw [four12.1,four12.2]; decide⟩

assert_kernel_only lags12
assert_kernel_only four12
assert_kernel_only triangle_four_separation
assert_kernel_only triangle_counts
assert_kernel_only pairCount_eq_of_three
assert_kernel_only pairCount_eq
assert_kernel_only pair_sum_eq
assert_kernel_only pair_histogram_eq

end TetraStereo.Combinatorics.Universal.Mode
