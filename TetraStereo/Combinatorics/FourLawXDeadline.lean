import TetraStereo.Combinatorics.FourLawXGrowth

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {p n : ℕ} [Fact p.Prime] {x b : Word p}

variable (K : Projector x) (L : Projector (flip x))

theorem permanent {t : ℕ} (h : joint K L 0 < joint K L t) :
    ∃ i < t, ∀ j ≥ i, joint K L j < joint K L (j+1) := by
  suffices ∃ i < t, joint K L i < joint K L (i+1) by
    obtain ⟨i,hi,g⟩ := this
    exact ⟨i,hi,rising_forever K L g⟩
  by_contra! no
  have low (j : ℕ) (hj : j ≤ t) : joint K L j ≤ joint K L 0 := by
    induction j with
    | zero => exact le_rfl
    | succ k ih => exact (no k hj).trans (ih (by omega))
  exact h.not_ge (low t le_rfl)

theorem double (p : ℕ) [Fact p.Prime] : 2 ≤ (1 + speed p)^p := by
  have h := one_add_mul_le_pow (show -2 ≤ speed p by linarith [speed_pos p]) p
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (p:ℝ)*speed p = 1 := by unfold speed; field_simp
  linarith

/-- A single exact quadratic reading forces the joint return past
its starting value by this explicit time, regardless of the other color. -/
theorem deadline {m : ℕ} (hm : p < 2^m)
    {f : Scalar p} (hb : b ∈ blocks x) (o : Order raw 2 f)
    (pos : f b ≠ 0) (no : ∀ z ∈ blocks x, z ≠ b → f z = 0) :
    joint K L 0 < joint K L (p*(m+1)) := by
  have z : (p:ℝ) < (2:ℝ)^m := by exact_mod_cast hm
  have bound : (2:ℝ)^(m+1) ≤ (1+speed p)^(p*(m+1)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (double p) _
  refine lt_of_le_of_lt (initial_ceiling K L) (lt_of_lt_of_le ?_
    (optimal_speed K L hb o pos no _))
  rw [pow_right_comm]
  apply lt_of_lt_of_le _ (pow_le_pow_left₀ (by positivity) bound 2)
  rw [pow_succ (2:ℝ) m]
  nlinarith only [sq_nonneg (p:ℝ),pow_lt_pow_left₀ z (by positivity) (by decide : 2 ≠ 0)]

theorem family_deadline {m : ℕ} (hm : p < 2^m) (hp : Odd p) (h : SingleClass x)
    (lo : 4 ≤ (ones x).card) (hi : (ones x).card < p) :
    ∃ i < p*(m+1), ∀ j ≥ i, joint K L j < joint K L (j+1) := by
  obtain ⟨_,hb,_,o,pos,no⟩ := exact_family hp h lo hi
  exact permanent K L (deadline K L hm hb o pos no)

assert_kernel_only permanent
assert_kernel_only deadline
assert_kernel_only family_deadline
#print axioms family_deadline
end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
