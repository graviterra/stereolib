import TetraStereo.Combinatorics.UniversalMolClarXYZProgress

/-! # A uniform inverse bound exponential only in the varying north bonds -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
theorem local_size (p q : Axis) : 1 ≤ ‖embed (bond p q true false)‖ := by
  have f : ∀ i j, (bond i j true false).1 ^ 2 + (bond i j true false).2 ^ 2 ≥ 1 := by
    decide +kernel
  have e : (1:ℝ) ≤ ‖embed (bond p q true false)‖ ^ 2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [embed,←pow_two]
    exact_mod_cast f p q
  nlinarith [norm_nonneg (embed (bond p q true false))]

variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {S : Finset (Pair E)}
  {v u a b : I} {y z : Bits I} {A : Pair E → ℂ} {ε : ℝ}

def anchor (I : Type*) : Bits I := Sum.elim (fun _ => false) (fun _ => true)
theorem base_size (c : Chart E) (d : Pair E) :
    1 ≤ ‖ordered (edge c (anchor I)) d‖ := by
  have m (P : Drawing E) : 1 ≤ ‖response c (anchor I) P‖ := by
    rw [response,Oblique.pattern,norm_prod]
    simpa only [prod_const_one] using prod_le_prod (s := (univ : Finset I))
      (f := fun _ => (1:ℝ)) (g := fun i => ‖edge c (anchor I) i (P.val i)‖)
      (fun _ _ => zero_le_one) (fun _ _ => local_size _ _)
  rw [value,norm_mul,Complex.norm_conj]
  exact one_le_mul_of_one_le_of_one_le (m d.1) (m d.2)

theorem weighted (r : Within c S A ε) (d : Pair E) (hd : d ∈ S) :
    ‖A d * ordered (edge c (anchor I)) d‖ ≤ 2 ^ depth c S * ε := by
  induction h : depth c S using Nat.strong_induction_on generalizing S ε with
  | h n ih =>
    have e := (norm_nonneg _).trans (r (anchor I))
    by_cases big : 1 < S.card
    · obtain ⟨T,t,m,b⟩ := step big r hd
      rw [h] at m
      have l := ih _ m b t rfl
      rw [←mul_assoc,←pow_succ] at l
      exact l.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) m) e)
    have g := r (anchor I)
    rw [total,sum_eq_single_of_mem d hd] at g
    · exact g.trans (le_mul_of_one_le_left e (one_le_pow₀ (by norm_num)))
    intro i hi m
    exact (big (one_lt_card.mpr ⟨i,hi,d,hd,m⟩)).elim

theorem stable (r : Within c S A ε) (d : Pair E) (hd : d ∈ S) :
    ‖A d‖ ≤ 2 ^ depth c S * ε := by
  have h := weighted r d hd
  rw [norm_mul] at h
  exact (le_mul_of_one_le_right (norm_nonneg _) (base_size c d)).trans h

theorem universal (r : Within c univ A ε) (d : Pair E) :
    ‖A d‖ ≤ 4 ^ (live c univ).card * ε := by
  have t := stable r d (mem_univ _)
  rw [show (4:ℝ) = 2^2 by norm_num,←pow_mul]
  exact t.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (depth_bound _ _)) ((norm_nonneg _).trans (r (anchor I))))

assert_kernel_only base_size
assert_kernel_only weighted
assert_kernel_only stable
assert_kernel_only universal
end
end TetraStereo.Clar.XYZ
