import TetraStereo.Engine.RingRotorSplitSwitchOrderSums

/-! # The remaining block at a balanced switch -/
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace TetraStereo.Engine.RingSaddle.Response.Order
variable {a z t : ℝ} {u w : Word}

theorem budget {r : ℝ} (a : ℝ) (hz : 0 < z) (hr : 0 < r) :
    0 < Q (block a z r) := by
  rw [reciprocal a z hr,e]
  have := D_pos a
  positivity

theorem down_tail (ha : 0 ≤ a) (hz : 0 < z) (ht : 0 < t) :
    let v := down a z ++ top a z
    let j := reading a (down a z ++ (top a z ++ bottom a z)) t / b a z
    1 / (b a z / W a v + (Q v * b a z) / t) ≤ j ∧
      j ≤ W a (down a z) / b a z + t / (Q (down a z) * b a z) := by
  have hd : Good (down a z) := admissible a z hz
  have hs := sq_pos_of_pos hz
  have hf : Good (bottom a z) := admissible a z hs
  have hj := inv_pos.mpr hs
  have hh : Good (top a z) := admissible a z hj
  have hb := b_pos a hz
  have hw : 0 < W a (down a z ++ top a z) := by
    rw [down,top,add_direct a z hz,direct a z hz,direct a z hj]
    have := D_pos a
    positivity
  have hq := (concatenated hd hh).q
  dsimp only
  constructor
  · rw [← List.append_assoc]
    refine le_trans ?_ (div_le_div_of_nonneg_right (bounds ha ht (concatenated hd hh) hf).1 hb.le)
    change 0 ≤ Q (down a z ++ top a z) at hq
    apply le_of_eq
    field_simp
  · refine (div_le_div_of_nonneg_right ((bounds ha ht hd (concatenated hh hf)).2
      (budget a hz hz)) hb.le).trans ?_
    rw [add_div,div_div]



theorem up_tail (ha : 0 ≤ a) (hz : 0 < z) (ht : 0 < t) :
    let v := up a z ++ bottom a z
    let j := reading a (up a z ++ (bottom a z ++ top a z)) t / b a z
    shunt (Q (up a z) * b a z / t) (W a (up a z) / b a z) ≤ j ∧
      j ≤ W a v / b a z + t * (1 / (Q v * b a z)) := by
  have hi := inv_pos.mpr hz
  have hu : Good (up a z) := admissible a z hi
  have hs := sq_pos_of_pos hz
  have hf : Good (bottom a z) := admissible a z hs
  have hh : Good (top a z) := admissible a z (inv_pos.mpr hs)
  have hb := b_pos a hz
  dsimp only
  constructor
  · refine le_trans ?_ (div_le_div_of_nonneg_right (bounds ha ht hu (concatenated hf hh)).1 hb.le)
    apply le_of_eq
    rw [shunt,div_right_comm (W a (up a z)) (1+_) (b a z)]
    have hx : Q (up a z) * b a z / t * (W a (up a z) / b a z) = Q (up a z) * W a (up a z) / t :=
      by field_simp
    rw [hx]
  · rw [← List.append_assoc]
    have hq : 0 < Q (up a z ++ bottom a z) := by
      rw [up,bottom,add_reciprocal a z hi]
      exact add_pos (budget a hz hi) (budget a hz hs)
    refine (div_le_div_of_nonneg_right ((bounds ha ht (concatenated hu hf) hh).2 hq) hb.le).trans ?_
    rw [add_div,div_div,← mul_div_assoc,mul_one]


assert_kernel_only up_tail
assert_kernel_only down_tail
end TetraStereo.Engine.RingSaddle.Response.Order
