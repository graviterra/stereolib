import TetraStereo.Combinatorics.UniversalMolFluxDepthRingRiseSites

/-!
# The fractional depth of a contact on a unit rail

Relative to the common initial depth, the vertices on a rail have
integer heights. Meeting edges therefore have equal or complementary
local parameters, including contacts at their ends.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring
open HexagonStrip
variable {n i j : ℕ} {z : Profile} {s t : ℝ}

private theorem unit_step (u : units n z) (hi : i < top n) :
    z (i+1) false - z i false = 1 ∨ z (i+1) false - z i false = -1 := by
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [one_pow]; exact u i hi false)

private theorem integral_depth (u : units n z) (hi : i ≤ top n) :
    ∃ m : ℤ, z i false = z 0 false + m := by
  induction i with
  | zero => exact ⟨0,by simp⟩
  | succ i ih =>
    obtain ⟨m,e⟩ := ih (by omega)
    rcases unit_step u (show i < top n from hi) with h|h
    · exact ⟨m+1,by push_cast; linarith⟩
    exact ⟨m-1,by push_cast; linarith⟩

private theorem integral_pair (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (e : ∃ m : ℤ, s - t = m ∨ s + t = m) : s = t ∨ s + t = 1 := by
  obtain ⟨m,d|d⟩ := e
  · have l : -1 ≤ m := by exact_mod_cast (show (-1 : ℝ) ≤ m by linarith [hs.1,ht.2])
    have r : m ≤ 1 := by exact_mod_cast (show (m : ℝ) ≤ 1 by linarith [hs.2,ht.1])
    interval_cases m <;> norm_num at d <;>
      first | left; linarith | right; linarith [hs.1,hs.2,ht.1,ht.2]
  have l : 0 ≤ m := by exact_mod_cast (show (0 : ℝ) ≤ m by linarith [hs.1,ht.1])
  have r : m ≤ 2 := by exact_mod_cast (show (m : ℝ) ≤ 2 by linarith [hs.2,ht.2])
  interval_cases m <;> norm_num at d <;>
    first | right; linarith | left; linarith [hs.1,hs.2,ht.1,ht.2]

theorem shell_phase (u : units n z) (hi : i < top n) (hj : j < top n)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (eq : arc (place n z) i false s = arc (place n z) j false t) :
    s = t ∨ s + t = 1 := by
  obtain ⟨a,ha⟩ := integral_depth u hi.le
  obtain ⟨b,hb⟩ := integral_depth u hj.le
  have e := congrArg (fun v : V => v 2) eq
  simp [arc,place,lift] at e
  apply integral_pair hs ht
  rcases unit_step u hi with l|l <;> rcases unit_step u hj with r|r <;> rw [l,r] at e
  · exact ⟨b-a,Or.inl (by push_cast; linarith)⟩
  · exact ⟨b-a,Or.inr (by push_cast; linarith)⟩
  · exact ⟨a-b,Or.inr (by push_cast; linarith)⟩
  exact ⟨a-b,Or.inl (by push_cast; linarith)⟩

theorem shell_same (u : units n z) (hi : i < top n)
    (eq : arc (place n z) i false s = arc (place n z) i false t) :
    s = t := by
  have e := congrArg (fun v : V => v 2) eq
  simp [arc,place,lift] at e
  rcases unit_step u hi with h|h <;> simpa [h] using e

theorem shell_end (u : units n z) (hi : i < top n) (hj : j < top n)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (eq : arc (place n z) i false s = arc (place n z) j false t)
    (endpt : s = 0 ∨ s = 1) :
    (i:ℝ) + s = (j:ℝ) + t := by
  have d : t = 0 ∨ t = 1 := by
    rcases shell_phase u hi hj hs ht eq with a|a <;>
      rcases endpt with h|h <;> first | left; linarith | right; linarith
  rcases endpt with rfl|rfl <;> rcases d with rfl|rfl <;>
    simp [arc] at eq
  all_goals
    have e := (drawing_eq_iff _ _ _ _ _).mp ((place_eq_iff _ _ _ _ _ _).mp eq).1
    simpa using congrArg (fun k : ℕ => (k:ℝ)) e.1

assert_kernel_only shell_phase
assert_kernel_only shell_same
assert_kernel_only shell_end

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring
