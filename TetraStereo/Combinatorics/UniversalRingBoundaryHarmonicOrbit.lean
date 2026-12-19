import TetraStereo.Combinatorics.UniversalRingBoundaryHarmonic

/-!
# Exact orbit identification and a common reflection

The two real readings identify one amplitude up to the dihedral action.
For several amplitudes of the same frequency, separate boundary tests
can select different axes. The off-diagonal imaginary products detect
precisely the remaining obstruction to a common axis.
-/
noncomputable section
namespace TetraStereo.Combinatorics.RingBoundary.Harmonic

variable {n : ℕ}

theorem separates_iff (hn : 0 < n) (w z : ℂ) :
    measure n w = measure n z ↔ ∃ η : ℂ, η^n = 1 ∧ (η*z = w ∨ η*star z = w) := by
  have aux (x : ℂ) : (‖x‖^2)^n = (x^n).re^2 + (x^n).im^2 := identity n x
  constructor
  · intro h
    have hr : (w^n).re = (z^n).re := congrArg Prod.snd h
    have hnrm : ‖w‖^2 = ‖z‖^2 := congrArg Prod.fst h
    have im : (w^n).im^2 = (z^n).im^2 := by
      have hw := aux w
      rw [hr,hnrm,aux z] at hw
      exact add_left_cancel hw.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp im with e|e
    · obtain ⟨η,hη,he⟩ := (pow_iff hn w z).mp (Complex.ext hr e)
      exact ⟨η,hη,.inl he⟩
    · have eq : w^n = (star z)^n := by
        rw [← star_pow,Complex.star_def]
        exact Complex.ext hr e
      obtain ⟨η,hη,he⟩ := (pow_iff hn w (star z)).mp eq
      exact ⟨η,hη,.inr he⟩
  · rintro ⟨η,hη,h|h⟩
    · rw [← h]
      simp only [measure, norm_mul, Complex.norm_eq_one_of_pow_eq_one hη hn.ne', one_mul,
        mul_pow,hη]
    · rw [← h, Complex.star_def]
      simp only [measure, norm_mul, Complex.norm_eq_one_of_pow_eq_one hη hn.ne', one_mul,
        mul_pow,hη,Complex.norm_conj,← map_pow,Complex.conj_re]

/-- Multiplication by one common root of unity after conjugation.
The compatibility condition is vacuous for zero modes. -/
theorem common_iff (hn : 0 < n) {ι : Type*} (z : ι → ℂ) :
    (∃ η : ℂ, η^n = 1 ∧ ∀ i, η * star (z i) = z i) ↔
      (∀ i, measure n (z i) ∈ frontier (Set.range (measure n))) ∧
      ∀ i j, (z i * star (z j)).im = 0 := by
  have align (i j : ι) : (z i * star (z j)).im = 0 ↔ z j * star (z i) = z i * star (z j) := by
    rw [← Complex.conj_eq_iff_im, ← Complex.star_def, star_mul, star_star]
  constructor
  · rintro ⟨η,hη,h⟩
    refine ⟨fun i => (boundary_iff hn _).mpr ⟨η,hη,h i⟩,fun i j => (align i j).mpr ?_⟩
    calc
      _ = (η * star (z j)) * star (z i) := by rw [h j]
      _ = (η * star (z i)) * star (z j) := mul_right_comm _ _ _
      _ = _ := by rw [h i]
  · rintro ⟨h,e⟩
    by_cases zero : ∀ i, z i = 0
    · exact ⟨1,one_pow _,fun i => by simp [zero i]⟩
    obtain ⟨i,hi⟩ := not_forall.mp zero
    obtain ⟨η,hη,he⟩ := (boundary_iff hn _).mp (h i)
    refine ⟨η,hη,fun j => mul_right_cancel₀ (star_ne_zero.mpr hi) ?_⟩
    rw [mul_right_comm,he,(align i j).mp (e i j)]

assert_kernel_only separates_iff
assert_kernel_only common_iff

end TetraStereo.Combinatorics.RingBoundary.Harmonic

