import TetraStereo.Combinatorics.UniversalMolClarSixFrameHorizontal

/-! # Real separators in odd polynomial degree from an axis and a hyperbola
-/
namespace TetraStereo.Clar.Six.Frame
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial
variable {m : ℕ} {S : Finset ℂ}

def elevated (m : ℕ) := univ.image (fun j : Fin m => (j.val : ℂ) + Complex.I)

theorem elevated_horizontal (m : ℕ) (z) (h : z ∈ elevated m) : z.im = 1 := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  simp

theorem elevated_above (m : ℕ) : Above (elevated m) :=
  fun z e => (elevated_horizontal m z e).symm ▸ zero_lt_one

theorem elevated_card (m : ℕ) : (elevated m).card = m := by
  have e : Function.Injective (fun j : Fin m => (j.val : ℂ) + Complex.I) :=
    fun _ _ h => Fin.ext (Nat.cast_injective (R := ℂ) (add_right_cancel h))
  rw [elevated,card_image_of_injective _ e,card_univ,Fintype.card_fin]

theorem odd_section (o : Odd m) : RealSection m (folded m (elevated (m-2))) := by
  intro P Q p q r t f s
  obtain ⟨H,A,B,d⟩ := descend f (s.resonant p q) r t p q
  obtain ⟨T,u,w,e⟩ := d.survive (elevated_above _) s
  rw [elevated_card] at w
  have a := d.first
  have b := d.second
  obtain ⟨j,h⟩ := o
  have z : 2*max A.natDegree B.natDegree ≤ T.card+1 := by omega
  exact horizontal (fun y v => elevated_horizontal _ y (u v)) z A B
    (le_max_left _ _) (le_max_right _ _) d.free e

theorem odd_strong (o : Odd m) (p : 3 ≤ m) : ∃ T, Strong m T := by
  apply completion _ (folded_above _ (elevated_above _)) (odd_section o)
  rw [folded_count _ (elevated_above _),elevated_card]
  omega

/-- The existence direction uses no external real-section or frame-classification axiom. -/
theorem strong (p : 0 < m) (u : ∀ d : ℕ, m ≠ 2^d) : ∃ T, Strong m T := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.even_or_odd m with e|o
    · obtain ⟨r,h⟩ := e
      have a : m = 2*r := by omega
      obtain ⟨S,b⟩ := ih r (by omega) (by omega) (fun d v =>
        u (d+1) (by rw [pow_succ,a,v,mul_comm]))
      rw [a]
      exact doubling b (by omega)
    have e := u 0
    have v := u 1
    simp only [pow_zero,pow_one] at e v
    exact odd_strong o (by omega)

assert_kernel_only odd_section
assert_kernel_only strong
end
end TetraStereo.Clar.Six.Frame
