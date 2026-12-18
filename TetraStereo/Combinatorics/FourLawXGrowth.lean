import TetraStereo.Combinatorics.FourLawXCoset

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {p n : ℕ} [Fact p.Prime] {x b : Word p}

variable {f : Scalar p} {c : ℝ}

/-- Any positive relative score forces a specified exponential
contribution to the two-color return. No spectral limit is needed. -/
theorem lower (K : Projector x) (L : Projector (flip x)) (hb : b ∈ blocks x)
    (o : Order raw 2 f) (nz : 0 < mass x f) (hc : 0 < c)
    (h : c * mass x f ≤ scoreAt x b f) (j : ℕ) :
    c * ((1 + speed p * c)^2)^j ≤ joint K L j := by
  let a := 1 + speed p * c
  have ht := speed_pos p
  have ha : 1 < a := by unfold a; linarith [mul_pos ht hc]
  have init : a * mass x f ≤ rate x b (speed p) f := by
    unfold a
    rw [rate_eq]
    linarith [mul_le_mul_of_nonneg_left h ht.le]
  obtain ⟨m,g⟩ := growth K (safe_step hb ht.le (speed_ok x)) o ha init j
  rw [rate_eq] at g
  have s : c * mass x (walk K b (speed p) f j) ≤ scoreAt x b (walk K b (speed p) f j) := by
    apply le_of_mul_le_mul_left _ ht
    unfold a at g
    linarith only [g]
  have one : c * (a^2)^j ≤ mass x (walk K b (speed p) (K.P b) j) := by
    apply le_of_mul_le_mul_right _ nz
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left m hc.le).trans
      (s.trans (target_bound K hb (speed p) o j))
  have all0 : c * (a^2)^j ≤ totalReturn K (speed p) j := by
    rw [total_mass]
    exact one.trans (single_le_sum (f := fun z => mass x (walk K z (speed p) (K.P z) j))
      (fun _ _ => mass_nonneg _ _) hb)
  exact all0.trans (le_add_of_nonneg_right (total_nonnegative L _ j))

theorem initial_ceiling (K : Projector x) (L : Projector (flip x)) :
    joint K L 0 ≤ (2:ℝ)*p^2 := by
  have cap (v : Word p) : capacity v ≤ p*p := by
    apply le_trans _ (small v)
    unfold capacity
    have a := Submodule.finrank_le (tests v)
    simpa using a
  rw [joint_start]
  have h : capacity x + capacity (flip x) ≤ 2*p^2 := by
    rw [sq,two_mul]
    exact Nat.add_le_add (cap _) (cap _)
  exact_mod_cast h

theorem optimal_speed (K : Projector x) (L : Projector (flip x)) (hb : b ∈ blocks x)
    (o : Order raw 2 f) (pos : f b ≠ 0) (no : ∀ z ∈ blocks x, z ≠ b → f z = 0)
    (j : ℕ) : ((1 + speed p)^2)^j ≤ joint K L j := by
  have m : mass x f = f b^2 := by
    rw [mass,sum_eq_single_of_mem b hb (fun z hz ne => by rw [no z hz ne];norm_num)]
  have s : scoreAt x b f = f b^2 := by
    rw [scoreAt,sum_eq_single_of_mem b hb (fun z hz ne => by simp [margin,no z hz ne])]
    simp [margin,missing_self]
  have a := lower K L hb o (by rw [m];exact sq_pos_of_ne_zero pos)
    (by norm_num : (0:ℝ) < 1) (by rw [m,s,one_mul]) j
  simpa only [one_mul,mul_one] using a

assert_kernel_only lower
assert_kernel_only initial_ceiling
assert_kernel_only optimal_speed

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
