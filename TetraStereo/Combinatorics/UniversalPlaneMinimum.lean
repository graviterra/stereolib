import TetraStereo.Combinatorics.UniversalPlaneWindow

/-!
# A metered exact minimizer for squared leg error at 15/8

One parity decision tests zero error. Only failures need a Boolean
search. The returned rational is the *least* feasible real error.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Copies
open NAE HexagonCage.Runtime
variable {n m : ℕ} (C : Fin m → Clause n)

theorem exact_alternates :
    (bandM C (15/8) (15/8)).out = true ↔ Alternates C := by
  rw [bandM_iff]
  have test := system_window C 0 le_rfl
  norm_num at test ⊢
  exact test

def minimumM : Meter ℚ :=
  (bandM C (15/8) (15/8)).next fun exactFit =>
    if exactFit then unitOp 0 else
      (searchM C).localOp fun mixed => if mixed then 1/4 else 1/2

theorem minimumM_least : IsLeast (Errors C) ((minimumM C).out : ℝ) := by
  have neg (h : ¬ Mixed C) : ¬ Alternates C := by
    rintro ⟨s,a⟩
    exact h ⟨s,fun j e => (a j).2 e.1⟩
  have mix : (searchM C).out = true ↔ Mixed C := searchM_iff C
  simp only [minimumM,Meter.next,Meter.localOp,unitOp]
  rcases error_trichotomy C with ⟨a,fit⟩ | ⟨a,b,fit⟩ | ⟨b,fit⟩
  · rw [if_pos ((exact_alternates C).mpr a)]
    simpa using fit
  · rw [if_neg (mt (exact_alternates C).mp a),if_pos (mix.mpr b)]
    simpa using fit
  rw [if_neg (mt (exact_alternates C).mp (neg b)),if_neg (mt mix.mp b)]
  simpa using fit

theorem minimumM_iff (e : ℝ) :
    ((minimumM C).out : ℝ) ≤ e ↔ e ∈ Errors C := by
  obtain ⟨⟨nonneg,fit⟩,least⟩ := minimumM_least C
  refine ⟨fun bound => ⟨nonneg.trans bound,?_⟩, fun h => least h⟩
  rw [system_window C _ (nonneg.trans bound)]
  rcases (system_window C _ nonneg).mp fit with a | ⟨b,s⟩ | c
  · exact .inl a
  · exact .inr (.inl ⟨b.trans bound,s⟩)
  exact .inr (.inr (c.trans bound))

theorem minimumM_three :
    (minimumM (fun j => (Three.expand C).get j)).out ≤ 1/4 ↔ Three.Sat C := by
  let D := fun j => (Three.expand C).get j
  have hard := hard3 C (13/8) (17/8) (by norm_num)
    (by norm_num [Hard,Hub.adjacentCut,max_def])
  have test := minimumM_iff D (1/4)
  norm_num [Errors] at test hard
  rw [show (1:ℝ)/4 = ((1/4:ℚ):ℝ) by norm_num, Rat.cast_le] at test
  exact test.trans hard.symm

theorem minimumM_steps : (minimumM C).steps =
    binaryCost n m + 6 + (if (bandM C (15/8) (15/8)).out then 0 else (searchM C).steps) := by
  have cnt := bandM_binary C (15/8) (15/8) le_rfl
    (by norm_num [Hard,Hub.adjacentCut,max_def])
  simp only [minimumM,Meter.next,cnt]
  split
  · simp only [unitOp]
  simp only [Meter.localOp]
  omega

theorem minimumM_bound :
    (minimumM C).steps ≤ binaryCost n m + 6 + searchCost n m := by
  rw [minimumM_steps]
  have b := searchM_steps C
  split <;> omega

assert_kernel_only exact_alternates
assert_kernel_only minimumM_least
assert_kernel_only minimumM_iff
assert_kernel_only minimumM_three
assert_kernel_only minimumM_steps
assert_kernel_only minimumM_bound
end TetraStereo.Combinatorics.UniversalStereo.Plane.Copies
