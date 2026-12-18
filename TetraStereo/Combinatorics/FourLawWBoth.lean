import TetraStereo.Combinatorics.FourLawWPairs

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {n p : ℕ} [NeZero n] {x b : Word n} {f g : Scalar n} {t : ℝ}

/-- A common safe scale works for both choices of the marked bit. -/
def speed (n : ℕ) : ℝ := 1 / (n:ℝ)

theorem speed_pos (n : ℕ) [NeZero n] : 0 < speed n := by
  unfold speed
  exact one_div_pos.mpr (by exact_mod_cast (NeZero.pos n))

theorem speed_ok (x : Word n) : speed n * (wt x - 2) ≤ 1 := by
  have a : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have h : 0 ≤ wt (flip x) := by rw [wt_card]; positivity
  have w := wt_flip x
  rw [speed,one_div,inv_mul_le_iff₀ a]
  linarith

/-- The two orientations enter with equal weights. The process starts
at the sum of the dimensions, even if one side has no marked roots. -/
def joint (K : Projector x) (L : Projector (flip x)) (j : ℕ) : ℝ :=
  totalReturn K (speed n) j + totalReturn L (speed n) j

theorem joint_start (K : Projector x) (L : Projector (flip x)) :
    joint K L 0 = (capacity x : ℝ) + capacity (flip x) := by
  rw [joint,initial,initial]

theorem total_nonnegative (K : Projector x) (t : ℝ) (j : ℕ) :
    0 ≤ totalReturn K t j := by
  rw [total_mass]
  exact sum_nonneg fun _ _ => mass_nonneg _ _

theorem grows (K : Projector x) (L : Projector (flip x)) (h : Wins x ∨ Wins (flip x))
    (R : ℝ) : ∃ j, R < joint K L j := by
  rcases h with h|h
  · obtain ⟨j,g⟩ := total_growth K (speed_pos _) (speed_ok _) h R
    exact ⟨j,g.trans_le (le_add_of_nonneg_right (total_nonnegative _ _ _))⟩
  obtain ⟨j,g⟩ := total_growth L (speed_pos _) (speed_ok _) h R
  exact ⟨j,g.trans_le (le_add_of_nonneg_left (total_nonnegative _ _ _))⟩

variable [Fact p.Prime] {v : Word p}

theorem joint_declines (K : Projector v) (L : Projector (flip v))
    (no : execute (parityCounts 6 v) = ∅) : Antitone (joint K L) := by
  rw [← not_nonempty_iff_eq_empty,precise,not_or] at no
  exact (declining K (speed_pos _) (speed_ok _) no.1).add
    (declining L (speed_pos _) (speed_ok _) no.2)

/-- No preferred root, marked color or polynomial coefficients enter
as targets. The walk is evaluated on a source word, not on its table. -/
theorem decoder_iff (K : Projector v) (L : Projector (flip v)) :
    (execute (parityCounts 6 v)).Nonempty ↔ ∃ j, joint K L 0 < joint K L j := by
  refine ⟨fun h => grows K L ((precise v).mp h) _,?_⟩
  rintro ⟨j,hi⟩
  rw [nonempty_iff_ne_empty]
  exact fun no => hi.not_ge (joint_declines K L no (Nat.zero_le j))

theorem six_of_increase (K : Projector v) (L : Projector (flip v))
    {i j : ℕ} (le : i ≤ j) (h : joint K L i < joint K L j) (w : Word p) :
    parityCounts 6 v = parityCounts 6 w ↔ v ∈ views w := by
  apply identified v
  exact nonempty_iff_ne_empty.mpr fun no => h.not_ge (joint_declines K L no le)

assert_kernel_only grows
assert_kernel_only decoder_iff
assert_kernel_only six_of_increase
#print axioms decoder_iff

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost
