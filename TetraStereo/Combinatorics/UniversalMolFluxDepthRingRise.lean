import TetraStereo.Combinatorics.UniversalMolFluxDepthRing

/-!
# The rising reference ring is embedded

The third coordinate recovers the continuous rail parameter. Away
from the common ends, the plane x = 2 strictly separates the rails.
Coincidence along a rail therefore requires identical parameters.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring
open HexagonStrip
variable {n : ℕ}

theorem rising_joins (n : ℕ) : joins n rising := ⟨rfl,rfl⟩

theorem rising_units (n : ℕ) : units n rising := by
  intro i _ b
  simp [rising]

private theorem arc_x (i : ℕ) (b : Bool) (s : ℝ) :
    arc (place n rising) i b s 0 = (drawing n i b).1 +
      s * ((drawing n (i+1) b).1 - (drawing n i b).1) := by
  simp [arc,place,lift]

theorem rising_parameter (i : ℕ) (b : Bool) (s : ℝ) :
    arc (place n rising) i b s 2 = (i:ℝ) + s := by
  simp [arc,place,lift,rising]

private theorem apart (hn : 0 < n) {i : ℕ} (hi : i < top n)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (lo : 0 < (i:ℝ) + s) (up : (i:ℝ) + s < top n) :
    arc (place n rising) i false s 0 < 2 ∧ 2 < arc (place n rising) i true s 0 := by
  rw [arc_x,arc_x]
  obtain ⟨pos,le⟩ := hs
  have first : i ≠ top n := hi.ne
  have last : i+1 ≠ 0 := by omega
  by_cases left : i = 0
  · simp [drawing,left,show 1 ≠ top n by unfold top; omega,side]
    simp [left] at lo
    constructor <;> linarith
  by_cases right : i+1 = top n
  · have strict : s < 1 := by
      rw [← right,Nat.cast_add,Nat.cast_one] at up
      linarith
    simp only [drawing,left,first,right,or_true,or_false,
      Bool.false_eq_true,↓reduceIte,side]
    split <;> constructor <;> linarith
  simp only [drawing,left,first,last,right,or_false,Bool.false_eq_true,↓reduceIte,side]
  split_ifs <;> constructor <;> linarith

theorem rising_clear (hn : 0 < n) : clear n (place n rising) := by
  intro i j hi hj b c s t hs ht eq
  have same := congrArg (fun v : V => v 2) eq
  simp only [rising_parameter] at same
  refine ⟨same,?_⟩
  by_cases low : (i:ℝ) + s = 0
  · exact Or.inr (Or.inl low)
  by_cases high : (i:ℝ) + s = top n
  · exact Or.inr (Or.inr high)
  have lo : 0 < (i:ℝ) + s :=
    lt_of_le_of_ne (add_nonneg (Nat.cast_nonneg _) hs.1) (Ne.symm low)
  have up : (i:ℝ) + s < top n := by
    have endpt : ((i+1:ℕ) : ℝ) ≤ top n := by exact_mod_cast hi
    push_cast at endpt
    exact lt_of_le_of_ne ((add_le_add le_rfl hs.2).trans endpt) high
  have a := apart hn hi hs lo up
  have d := apart hn hj ht (same ▸ lo) (same ▸ up)
  have x := congrArg (fun v : V => v 0) eq
  left
  cases b <;> cases c
  · rfl
  · exact False.elim ((a.1.trans d.2).ne x)
  · exact False.elim ((d.1.trans a.2).ne x.symm)
  rfl

assert_kernel_only rising_joins
assert_kernel_only rising_units
assert_kernel_only rising_parameter
assert_kernel_only rising_clear

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring
