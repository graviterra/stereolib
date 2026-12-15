import TetraStereo.Combinatorics.UniversalPlaneCopies
import TetraStereo.Combinatorics.UniversalPlaneHubRange

/-!
# Copying literal signs by single measured distances

Each occurrence has its own position, even when literals repeat. The
copy edge is exactly as long as its horizontal projection. It forces
equality of heights. All constraints here are pair distances.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Copies
open NAE HexagonStrip HexagonCage
variable {n m : ℕ} (C : Fin m → Clause n)

def wire (j : Fin m) (k : Fin 3) : ℚ :=
  (t (slot n j k) - t (origin m (pick (C j) k)))^2

def Wired (p : Label (n+3*m) → V) :=
  ∀ j k, ‖p (.inr (slot n j k)) - p (.inr (origin m (pick (C j) k)))‖^2 = (wire C j k : ℝ)

theorem same_height (g : Fin n → Bool) (x y : Literal n) :
    ‖point (bits g) (.inr x) - point (bits g) (.inr y)‖^2 = (((t x - t y)^2:ℚ):ℝ) ↔
      eval g x = eval g y := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs]
  change ((t x:ℝ)-t y)^2 + ((0:ℚ) - (0:ℚ) : ℝ)^2 +
    (sign (eval g x) - sign (eval g y))^2 = _ ↔ _
  cases eval g x <;> cases eval g y <;> norm_num [sign]

theorem wired_iff (g : Fin (n+3*m) → Bool) :
    Wired C (point (bits g)) ↔
      ∀ j k, eval g (slot n j k) = eval g (origin m (pick (C j) k)) := by
  simp only [Wired,wire,same_height]

theorem normalized {p : Label (n+3*m) → V} (rows : (frame _).Reads p)
    (inj : Function.Injective p) (copy : Wired C p) :
    ∃ (s : Fin n → Bool) (g : Fin (n+3*m) → Bool), Proper p (point (bits g)) ∧
      ∀ j k, eval g (slot n j k) = eval s (pick (C j) k) := by
  obtain ⟨_,mo⟩ := (frame _).normalize_proper (by rw [u_one]; exact one_pos)
    (by rw [w_one]; exact one_pos) rows
  rw [pose_eq] at mo
  have pinj := (proper_injective mo).mp inj
  rw [decoded _ pinj] at mo
  let g := extract ((frame (n+3*m)).signs p)
  have motion : Proper p (point (bits g)) := mo
  have w : Wired C (point (bits g)) := fun j k =>
    (proper_distances motion _ _).symm.trans (copy j k)
  obtain ⟨s,e⟩ := restriction m g
  exact ⟨s,g,motion,fun j k => ((wired_iff C g).mp w j k).trans (e _)⟩

theorem wire_nonneg (j : Fin m) (k : Fin 3) : 0 ≤ wire C j k := sq_nonneg _

assert_kernel_only same_height
assert_kernel_only wired_iff
assert_kernel_only normalized
end TetraStereo.Combinatorics.UniversalStereo.Plane.Copies
