import TetraStereo.Combinatorics.UniversalRingFlexMotion

/-! # An equilateral ring always has a bend

At a site maximizing squared norm, the two equal-length incident edges
cannot continue straight through the site. This works in any orientation.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Flex
open HexagonStrip Filter Topology Set
open scoped InnerProductSpace
noncomputable section

theorem apex {x a b : V} (xa : x ≠ a) (ab : a ≠ b)
    (ha : ‖a‖^2 ≤ ‖x‖^2) (hb : ‖b‖^2 ≤ ‖x‖^2)
    (same : ‖x-a‖^2 = ‖x-b‖^2) : Triangle x a b := by
  let w := (x-a)+(x-b)
  have eq : ⟪w,b-a⟫_ℝ = 0 := by
    have d : b-a = (x-a)-(x-b) := by abel
    rw [d,inner_sub_right]
    simp only [w,inner_add_left,real_inner_self_eq_norm_sq,
      real_inner_comm (x-b) (x-a),same]
    ring
  refine triangle_of_off ⟨w,eq,fun zero => ?_⟩ ab.symm
  have also : ⟪w,x-b⟫_ℝ = 0 := by
    rw [show x-b = x-a-(b-a) by abel,inner_sub_right,zero,eq,sub_self]
  have gone : w = 0 := by
    by_contra ne
    have pos := real_inner_self_pos.mpr ne
    have h : ⟪w,w⟫_ℝ = 0 := by
      change ⟪w,(x-a)+(x-b)⟫_ℝ = 0
      rw [inner_add_right,zero,also,add_zero]
    exact pos.ne' h
  have wx : ⟪x,w⟫_ℝ = 0 := by rw [gone,inner_zero_right]
  have pos : 0 < ‖x-a‖^2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr xa)) 2
  simp only [w,inner_add_right,inner_sub_right,real_inner_self_eq_norm_sq] at wx
  rw [norm_sub_sq_real,norm_sub_sq_real] at same
  rw [norm_sub_sq_real] at pos
  linarith only [ha,hb,same,wx,pos]

variable {I : Type} {bond : I → I → Prop} {p : I → V}

def EqualEdges (bond : I → I → Prop) (p : I → V) :=
  ∀ i j k, bond i j → bond i k → table p (i,j) = table p (i,k)

theorem Link.seed [Fintype I] [Nonempty I] (L : Link bond)
    (inj : Function.Injective p) (equal : EqualEdges bond p) : ∃ i, Bent bond p i := by
  obtain ⟨i,_,maxi⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖p i‖^2) Finset.univ_nonempty
  obtain ⟨a,b,ia,_,ab,pair⟩ := L.two i
  exact ⟨i,a,b,pair,apex (inj.ne ia) (inj.ne ab) (maxi a (Finset.mem_univ _))
    (maxi b (Finset.mem_univ _)) (equal i a b ((pair a).mpr (.inl rfl))
      ((pair b).mpr (.inr rfl)))⟩

assert_kernel_only apex
assert_kernel_only Link.seed

end
end TetraStereo.Combinatorics.RingBoundary.Flex
