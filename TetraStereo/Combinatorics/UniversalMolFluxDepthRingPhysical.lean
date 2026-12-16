import TetraStereo.Combinatorics.UniversalMolFluxDepthRingTraversal
import TetraStereo.Combinatorics.UniversalMolFluxDepthRingCorner

/-!
# A turn is exactly a single-site depth change of a simple labelled lift

Cut the polygon two steps before the upper join. Travel upwards on the
left, downwards on the right, then upwards on the left to the cut.
Both shared endpoints occur once. The comparison permits a common depth
translation because the records forget precisely this freedom. The
result concerns two simple configurations, without asserting that the
intermediate positions of a moving atom form a continuous feasible path.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring.Flip

variable {n : ℕ} {z : Profile}

def along (n : ℕ) (z : Profile) (i : ℕ) : ℝ :=
  if i < 2 then z (2*n-1+i) false
  else if i < 2*n+3 then z (2*n+3-i) true
  else z (i-(2*n+3)) false

theorem along_closed (hn : 3 ≤ n) (z : Profile) :
    along n z (4*n+2) = along n z 0 := by
  simp only [along,if_neg (show ¬ 4*n+2 < 2 by omega),
    if_neg (show ¬ 4*n+2 < 2*n+3 by omega),if_pos (show 0 < 2 by decide),
    show 4*n+2-(2*n+3) = 2*n-1 by omega, Nat.add_zero]

theorem upper_join (n : ℕ) (z : Profile) : along n z 2 = z (top n) true := by
  rw [along,if_neg (by decide),if_pos (by omega),show 2*n+3-2 = top n by unfold top; omega]

theorem lower_join (n : ℕ) (z : Profile) : along n z (2*n+3) = z 0 false := by
  rw [along,if_neg (by omega),if_neg (by omega),Nat.sub_self]

private theorem front (hn : 3 ≤ n) (hz : Simple n z) {i : ℕ} (hi : i ≤ 2) :
    along n z i = z (2*n-1+i) false := by
  by_cases h : i = 2
  · subst i
    rw [upper_join,show 2*n-1+2 = top n by unfold top; omega]
    exact ((closedEnds_iff n z).mp hz.1).2.symm
  rw [along,if_pos (by omega)]

private theorem back (hz : Simple n z) {i : ℕ} (hi : 2 ≤ i) (hj : i ≤ 2*n+3) :
    along n z i = z (2*n+3-i) true := by
  by_cases h : i = 2*n+3
  · subst i
    rw [lower_join,Nat.sub_self]
    exact ((closedEnds_iff n z).mp hz.1).1
  rw [along,if_neg (by omega),if_pos (by omega)]

private theorem finish (z : Profile) {i : ℕ} (hi : 2*n+3 ≤ i) :
    along n z i = z (i-(2*n+3)) false := by
  rw [along,if_neg (by omega),if_neg (by omega)]

private theorem forward_step {a b : ℝ} (u : (b-a)^2 = 1) :
    b-a = if decide (0 < b-a) then 1 else -1 := by
  have eq : (b-a)^2 = (1:ℝ)^2 := by rw [u,one_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e <;> simp [e]

private theorem reverse_step {a b : ℝ} (u : (b-a)^2 = 1) :
    a-b = if !decide (0 < b-a) then 1 else -1 := by
  rw [← neg_sub]
  have eq : (b-a)^2 = (1:ℝ)^2 := by rw [u,one_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e <;> simp [e]

theorem along_steps (hn : 3 ≤ n) (x : Record n) (hz : Simple n z)
    (e : (word n z,rightWord n z) = (toJoint hn x).val)
    (i : ℕ) (hi : i < 4*n+2) :
    along n z (i+1) - along n z i = if edge x i then 1 else -1 := by
  have u := (spatialBonds_iff n z).mp hz.2.1
  have read : edge x i = around hn (word n z,rightWord n z) ⟨i,hi⟩ := by
    rw [e]
    exact traversal hn x ⟨i,hi⟩
  rw [read]
  simp only [around]
  split
  next h =>
    rw [front hn hz (by omega),front hn hz (by omega)]
    exact forward_step (u (2*n-1+i) (by unfold top; omega) false)
  next h =>
    split
    next h' =>
      rw [back hz (by omega) (by omega),back hz (by omega) (by omega),
        show 2*n+3-(i+1) = 2*n+2-i by omega,
        show 2*n+3-i = 2*n+2-i+1 by omega]
      exact reverse_step (u (2*n+2-i) (by unfold top; omega) true)
    next h' =>
      rw [finish z (by omega),finish z (by omega),
        show i+1-(2*n+3) = i-(2*n+3)+1 by omega]
      exact forward_step (u (i-(2*n+3)) (by unfold top; omega) false)

variable {p q : Profile} (hn : 3 ≤ n) (x y : Record n)
    (hp : Simple n p) (hq : Simple n q)
    (ep : (word n p,rightWord n p) = (toJoint hn x).val)
    (eq : (word n q,rightWord n q) = (toJoint hn y).val)
include hp hq ep eq

theorem turn_iff_physical :
    Turn x y ↔ ∃ j < 4*n+2, ∃ c d : ℝ, d ≠ 0 ∧
      ∀ i < 4*n+2, along n q i - along n p i = c + if i = j then d else 0 :=
  turn_iff_corner x y _ _ (along_closed hn p) (along_closed hn q)
    (along_steps hn x hp ep) (along_steps hn y hq eq)

theorem physical_change {j : ℕ} (hj : j < 4*n+2) {c d : ℝ} (ne : d ≠ 0)
    (h : ∀ i < 4*n+2, along n q i - along n p i = c + if i = j then d else 0) :
    Turn x y ∧ (d = 2 ∨ d = -2) :=
  corner_turn (along_closed hn p) (along_closed hn q) (along_steps hn x hp ep)
    (along_steps hn y hq eq) hj ne h

theorem turn_iff_two :
    Turn x y ↔ ∃ j < 4*n+2, ∃ c d : ℝ, (d = 2 ∨ d = -2) ∧
      ∀ i < 4*n+2, along n q i - along n p i = c + if i = j then d else 0 := by
  rw [turn_iff_physical hn x y hp hq ep eq]
  constructor
  · rintro ⟨j,hj,c,d,ne,h⟩
    exact ⟨j,hj,c,d,(physical_change hn x y hp hq ep eq hj ne h).2,h⟩
  rintro ⟨j,hj,c,d,mag,h⟩
  exact ⟨j,hj,c,d,by rcases mag with rfl|rfl <;> norm_num,h⟩

assert_kernel_only along_closed
assert_kernel_only upper_join
assert_kernel_only lower_join
assert_kernel_only along_steps
assert_kernel_only turn_iff_physical
assert_kernel_only physical_change
assert_kernel_only turn_iff_two

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring.Flip
