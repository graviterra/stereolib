import TetraStereo.Combinatorics.UniversalMolClarSixCurveTests

/-! # Univariate restrictions and auxiliary roots on the nonnegative integers
-/
namespace TetraStereo.Clar.Six.Curve
open Finset LinearMap
open scoped ComplexConjugate
open scoped Classical
noncomputable section

open Polynomial
variable {n k : ℕ} {f g : ℂ → ℂ} {T : Finset ℕ}

def Low (f : ℂ → ℂ) (n : ℕ) := ∃ P : ℂ[X], P.natDegree < n ∧ ∀ z, P.eval z = f z

def D (T : Finset ℕ) : ℂ[X] := ∏ j ∈ T, (X - C (j : ℂ))

@[simp] theorem root_at {i : ℕ} (m : i ∈ T) : (D T).eval (i : ℂ) = 0 := by
  rw [D,eval_prod]
  exact prod_eq_zero m (by simp)

theorem nonzero (T : Finset ℕ) : D T ≠ 0 := by
  exact prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _

theorem left_half (T : Finset ℕ) {z : ℂ} (h : z.re < 0) : (D T).eval z ≠ 0 := by
  rw [D,eval_prod]
  apply prod_ne_zero_iff.mpr
  intro i _
  simp only [eval_sub,eval_X,eval_C,sub_ne_zero]
  intro e
  rw [e,Complex.natCast_re] at h
  exact (Nat.cast_nonneg i).not_gt h

theorem real_root (T : Finset ℕ) (x : ℝ) : conj ((D T).eval (x : ℂ)) = (D T).eval (x : ℂ) := by
  simp [D,eval_prod]

theorem D_degree (T : Finset ℕ) : (D T).natDegree ≤ T.card := by
  rw [D]
  exact (natDegree_prod_le ..).trans (by simp only [natDegree_X_sub_C]; simp)

theorem Low.constant (w : ℂ) (n : ℕ) (h : 0 < n) : Low (fun _ => w) n :=
  ⟨C w,by simpa using h,fun _ => eval_C⟩

theorem Low.extend (u : Low f n) (v : Low g n) (m : T.card ≤ k) (t : ℂ) :
    Low (fun z => t * (D T).eval z * f z + g z) (n+k) := by
  obtain ⟨P,e,p⟩ := u
  obtain ⟨Q,d,q⟩ := v
  refine ⟨C t * D T * P + Q,?_,fun z => by simp [p,q]⟩
  have b : (C t * D T * P).natDegree < n+k := by
    have a := natDegree_mul_le (p := C t * D T) (q := P)
    have r := natDegree_mul_le (p := C t) (q := D T)
    rw [natDegree_C] at r
    have := D_degree T
    omega
  exact (natDegree_add_le _ _).trans_lt (max_lt b (by omega))

theorem Low.naturals (u : Low f n) (v : ∀ i : ℕ, f i = 0) : ∀ z, f z = 0 := by
  obtain ⟨P,_,p⟩ := u
  have h : P = 0 := by
    apply P.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono
    rintro _ ⟨i,rfl⟩
    simp [p,v]
  exact fun z => by rw [←p,h,eval_zero]

theorem Low.cancel (u : Low f n) (v : ∀ z, (D T).eval z * f z = 0) : ∀ z, f z = 0 := by
  obtain ⟨P,_,p⟩ := u
  have h : D T * P = 0 := by
    apply Polynomial.funext
    intro z
    rw [eval_mul,p,v,eval_zero]
  have e := (mul_eq_zero.mp h).resolve_left (nonzero T)
  exact fun z => by rw [←p,e,eval_zero]

assert_kernel_only Low.extend
assert_kernel_only Low.naturals
assert_kernel_only Low.cancel
end
end TetraStereo.Clar.Six.Curve
