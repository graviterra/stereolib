import TetraStereo.Combinatorics.FourLawCycSupport

/-! Fourier inversion gives binary samples on two rotations of a six-cycle. -/

namespace TetraStereo.Four.Law.Spectral.Binary.Cyclic
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {s t : AddChar G ℂ} {n : ℕ} {i : I}

open Polynomial

variable {q a : G} {w z : ℂ} {e : AddChar G ℂ → ℕ}

/-- Multiply the Laurent polynomial by X². -/
private def sample (x : G → I → ℂ) (i : I) (e : AddChar G ℂ → ℕ) (b : G) : ℂ[X] :=
  C ((Fintype.card G : ℂ)⁻¹) * ∑ t : AddChar G ℂ, C (t (-b) * coeff x t i) * X ^ e t

private theorem degree_sample (he : ∀ t, e t ≤ 4) (b : G) :
    (sample x i e b).natDegree ≤ 4 := by
  unfold sample
  apply (natDegree_C_mul_le _ _).trans
  exact natDegree_sum_le_of_forall_le _ _ (fun t _ => (natDegree_C_mul_le _ _).trans
    ((natDegree_X_pow_le _).trans (he t)))

private theorem sample_eval
    (step : ∀ t : AddChar G ℂ, coeff x t i ≠ 0 → w^2 * t q = w^e t)
    (change : ∀ t : AddChar G ℂ, z^2 * coeff y t i = z^e t * t a * coeff x t i)
    (b : G) (j : ℕ) :
    (sample x i e b).eval (z*w^j) = (z*w^j)^2 * y (b+a-j • q) i := by
  have ne : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold sample
  rw [eval_mul,eval_C]
  apply mul_left_cancel₀ ne
  rw [← mul_assoc,mul_inv_cancel₀ ne,one_mul]
  rw [mul_left_comm (Fintype.card G : ℂ),← inversion,Finset.mul_sum]
  change evalRingHom (z*w^j) (∑ t : AddChar G ℂ, C (t (-b)*coeff x t i) * X ^ e t) = _
  rw [map_sum]
  refine sum_congr rfl (fun t _ => ?_)
  change (C (t (-b) * coeff x t i) * X ^ e t).eval (z*w^j) = _
  rw [eval_mul,eval_C,eval_pow,eval_X,mul_pow,mul_pow,show -(b+a-j • q) = -b + j • q + -a by abel,
    t.map_add_eq_mul,t.map_add_eq_mul,t.map_nsmul_eq_pow,pow_right_comm w j,pow_right_comm w j]
  have shift : t (-a) * t a = 1 := by rw [← t.map_add_eq_mul,neg_add_cancel,t.map_zero_eq_one]
  by_cases h : coeff x t i = 0
  · have zero : z^2 * coeff y t i = 0 := by rw [change,h,mul_zero]
    rw [h,mul_zero,zero_mul]
    symm
    calc
      _ = (z^2 * coeff y t i) * ((w^2)^j * (t (-b)*t q^j*t (-a))) := by ring
      _ = 0 := by rw [zero,zero_mul]
  calc
    _ = (w^2*t q)^j * t (-b) * (z^e t * coeff x t i) * (t (-a)*t a) := by
      rw [shift,step t h]
      ring
    _ = (w^2)^j * (t (-b)*t q^j*t (-a)) * (z^2 * coeff y t i) := by
      rw [mul_pow,change]
      ring
    _ = _ := by ring

private theorem on_grid (hy : ∀ b, y b i = 0 ∨ y b i = 1)
    (step : ∀ t : AddChar G ℂ, coeff x t i ≠ 0 → w^2 * t q = w^e t)
    (change : ∀ t : AddChar G ℂ, z^2 * coeff y t i = z^e t * t a * coeff x t i)
    (b : G) (j : ℕ) :
    SixGrid.BinaryAt (sample x i e b) (z*w^j) := by
  unfold SixGrid.BinaryAt
  rw [sample_eval step change]
  rcases hy (b+a-j • q) with h|h
  · exact .inl (by rw [h,mul_zero])
  exact .inr (by rw [h,mul_one])

theorem rotations (hx : ∀ b, x b i = 0 ∨ x b i = 1) (hy : ∀ b, y b i = 0 ∨ y b i = 1)
    (ns : coeff x s i ≠ 0) (hs : s q = w) (hw : IsPrimitiveRoot w 6)
    (hz : z ≠ 0) (he : ∀ t, e t ≤ 4)
    (step : ∀ t : AddChar G ℂ, coeff x t i ≠ 0 → w^2 * t q = w^e t)
    (change : ∀ t : AddChar G ℂ, z^2 * coeff y t i = z^e t * t a * coeff x t i) :
    z^6 = 1 := by
  have ne : w ≠ 1 := by
    intro eq
    have := hw.pow_inj (by decide : 0 < 6) (by decide : 1 < 6) (by rw [eq,one_pow,one_pow])
    omega
  obtain ⟨b,hb⟩ : ∃ b : G, x b i ≠ x (b-q) i := by
    by_contra! h
    apply ne
    apply mul_right_cancel₀ ns
    rw [one_mul,← hs,← neg_neg q,← coeff_translate]
    exact sum_congr rfl (fun t _ => by rw [h t,sub_eq_add_neg,add_comm t])
  have base (t : AddChar G ℂ) : (1:ℂ)^2 * coeff x t i = 1^e t * t 0 * coeff x t i := by
    simp
  have live : w ≠ 0 := hw.ne_zero (by decide)
  have v0 := sample_eval step base b 0
  have v1 := sample_eval step base b 1
  simp only [one_mul,add_zero,pow_zero,one_pow,zero_nsmul,sub_zero] at v0
  simp only [one_mul,add_zero,pow_one,one_nsmul] at v1
  refine SixGrid.sixth_root (degree_sample he b) hw hz (fun j _ => ?_)
    (fun j _ => on_grid hy step change b j) ?_ ?_
  · simpa only [one_mul] using on_grid hx step base b j
  · intro zero
    rw [zero,eval_zero] at v0 v1
    apply hb
    rw [← v0]
    exact (mul_eq_zero.mp v1.symm).resolve_left (pow_ne_zero _ live) |>.symm
  intro one
  rw [one,eval_pow,eval_X,one_pow] at v0
  rw [one,eval_pow,eval_X] at v1
  apply hb
  rw [← v0]
  exact mul_left_cancel₀ (pow_ne_zero 2 live) (by rw [mul_one]; exact v1)

assert_kernel_only rotations

end
end TetraStereo.Four.Law.Spectral.Binary.Cyclic
