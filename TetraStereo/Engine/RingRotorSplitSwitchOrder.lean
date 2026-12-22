import TetraStereo.Engine.RingRotorSplitSwitchProfile

/-!
# Reordering the same steps can reverse a transition

An excursion consists of r followed by its reciprocal. Each excursion
returns the product to one. Consequently W and Q are exactly additive
under their concatenation, irrespective of order.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace TetraStereo.Engine.RingSaddle.Response.Order

def D (a : ℝ) := 1+a^2
def b (a z : ℝ) := D a/z^2
def e (a z : ℝ) := z^4/D a
def block (a z r : ℝ) : Word := [(r,e a z),(r⁻¹,e a z)]
def up (a z : ℝ) := block a z z⁻¹
def down (a z : ℝ) := block a z z
def top (a z : ℝ) := block a z (z^2)⁻¹
def bottom (a z : ℝ) := block a z (z^2)
def rising (a z : ℝ) := up a z ++ (down a z ++ (top a z ++ bottom a z))
def falling (a z : ℝ) := down a z ++ (up a z ++ (bottom a z ++ top a z))

variable {a z r : ℝ}

theorem D_pos (a : ℝ) : 0 < D a := by unfold D; positivity
theorem b_pos (a : ℝ) (hz : 0 < z) : 0 < b a z := div_pos (D_pos _) (by positivity)

theorem admissible (a z : ℝ) (hr : 0 < r) : Good (block a z r) := by
  have he : 0 ≤ e a z := div_nonneg (by positivity) (D_pos _).le
  simp [Good,block,he,hr]

theorem concatenated {u v : Word} (hu : Good u) (hv : Good v) : Good (u++v) :=
  fun _ hm => (List.mem_append.mp hm).elim (hu _) (hv _)

theorem returns (a z : ℝ) (hr : 0 < r) : P (block a z r) = 1 := by
  simp [P,block,hr.ne']

theorem direct (a z : ℝ) (hr : 0 < r) :
    W a (block a z r) = D a * (1+r^2) + 4*a*r := by
  simp only [W,D,block,mul_zero,add_zero]
  field_simp
  ring

theorem reciprocal (a z : ℝ) (hr : 0 < r) :
    Q (block a z r) = e a z * (1+(r^2)⁻¹) := by
  simp only [Q,block,add_zero]
  field_simp
  ring

theorem add_direct (a z : ℝ) (hr : 0 < r) (u : Word) :
    W a (block a z r ++ u) = W a (block a z r) + W a u := by
  simp only [block,List.cons_append,List.nil_append,W]
  field_simp
  ring

theorem add_reciprocal (a z : ℝ) (hr : 0 < r) (u : Word) :
    Q (block a z r ++ u) = Q (block a z r) + Q u := by
  simp only [block,List.cons_append,List.nil_append,Q]
  field_simp
  ring

theorem matched (a : ℝ) (hz : 0 < z) :
    List.Perm (rising a z) (falling a z) ∧
    W a (rising a z) = W a (falling a z) ∧ Q (rising a z) = Q (falling a z) := by
  have h₁ := inv_pos.mpr hz
  have h₂ := sq_pos_of_pos hz
  have h₃ := inv_pos.mpr h₂
  unfold rising falling up down top bottom
  refine ⟨?_,?_,?_⟩
  · rw [← List.append_assoc,← List.append_assoc (block a z z)]
    exact List.Perm.append List.perm_append_comm List.perm_append_comm
  · simp only [add_direct _ _ h₁,add_direct _ _ hz,add_direct _ _ h₂,add_direct _ _ h₃]
    ring
  · simp only [add_reciprocal _ _ h₁,add_reciprocal _ _ hz,add_reciprocal _ _ h₂,
      add_reciprocal _ _ h₃]
    ring

assert_kernel_only matched
end TetraStereo.Engine.RingSaddle.Response.Order
