import TetraStereo.Combinatorics.FourLawFDeck

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {k l : ℕ}

/-- Our Fourier convention uses the character itself rather than its conjugate.
The inverse therefore evaluates at the negative position. -/
theorem inversion (x : G → I → ℂ) (i : I) (a : G) :
    ∑ s : AddChar G ℂ, s (-a) * coeff x s i = Fintype.card G * x a i := by
  classical
  simp only [coeff,mul_sum,← mul_assoc,← AddChar.map_add_eq_mul]
  rw [sum_comm]
  simp only [← sum_mul, AddChar.sum_apply_eq_ite,neg_add_eq_zero,ite_mul,zero_mul]
  simp

theorem separate (eq : ∀ s : AddChar G ℂ, ∀ i, coeff x s i = coeff y s i) :
    x = y := by
  funext a i
  apply mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card G : ℂ) ≠ 0)
  rw [← inversion,← inversion]
  exact sum_congr rfl fun s _ => by rw [eq s i]

/-- A phase character translates every channel by the same element. -/
theorem translate (r : AddChar (AddChar G ℂ) ℂ)
    (h : ∀ s : AddChar G ℂ, ∀ i, coeff y s i = r s * coeff x s i) :
    ∃ a : G, y = fun u => x (a+u) := by
  obtain ⟨a,ha⟩ := AddChar.doubleDualEquiv.surjective r
  refine ⟨-a,separate ?_⟩
  intro s i
  have he : r s = s a := by rw [← ha]; rfl
  rw [h,he]
  change _ = ∑ u, s u * x (-a+u) i
  rw [coeff_translate,neg_neg]

omit [Fintype G] in
theorem modes_append (L M : List (AddChar G ℂ × I)) :
    modes (L++M) = modes L + modes M := by simp [modes]

theorem spectrum_append (x : G → I → ℂ) (L M : List (AddChar G ℂ × I)) :
    spectrum x (L++M) = spectrum x L * spectrum x M := by simp [spectrum]

assert_kernel_only translate

end Spectral

end Law

end
end TetraStereo.Four
