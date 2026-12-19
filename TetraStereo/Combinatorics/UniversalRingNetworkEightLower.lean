import TetraStereo.Combinatorics.UniversalRingNetworkEightResidualRepair

/-!
# An obstruction to exact correction even with a moving frame

The two measured factors equal half the squared norms of the second
differences at the two putative midpoints. At any exact placement one
second difference vanishes. Its change is bounded by four times the
largest site displacement, including motion of both endpoints.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Eight
open HexagonStrip Flex Site

private theorem factors {q : Site → V} (h : Locked released base q)
    (inj : Function.Injective q) :
    ‖(q u - q a) + (q u - q b)‖^2 = 2 * (table q (u,a) + table q (u,b) - 2) ∧
    ‖(q v - q c) + (q v - q d)‖^2 = 2 * (table q (v,c) + table q (v,d) - 8) := by
  obtain ⟨T,f⟩ := frame_registration_released h (inj.ne (by decide)) (inj.ne (by decide))
  have len (i j : Site) (iu : i ≠ u) (iv : i ≠ v) (ju : j ≠ u) (jv : j ≠ v) :
      ‖q j - q i‖^2 = sq j i := by
    rw [← dist_eq_norm,← T.dist_eq,f i iu iv,f j ju jv,dist_eq_norm]
    exact base_sq j i
  have diff (i j k : Site) :
      ‖(q i-q j)+(q i-q k)‖^2 + ‖q k - q j‖^2 =
        2 * (table q (i,j) + table q (i,k)) := by
    simpa only [table,pow_two,sub_sub_sub_cancel_left] using
      parallelogram_law_with_norm ℝ (q i-q j) (q i-q k)
  have ab := len a b (by decide) (by decide) (by decide) (by decide)
  have cd := len c d (by decide) (by decide) (by decide) (by decide)
  norm_num [sq] at ab cd
  exact ⟨by linarith only [diff u a b,ab],by linarith only [diff v c d,cd]⟩

private theorem variation (q z : Site → V) (i j k : Site)
    (zero : (z i - z j) + (z i - z k) = 0) :
    ‖(q i - q j) + (q i - q k)‖^2 ≤ 16 * dist q z ^ 2 := by
  have step (x : Site) : ‖(q i-z i)-(q x-z x)‖ ≤ dist q z + dist q z := by
    refine (norm_sub_le _ _).trans ?_
    rw [← dist_eq_norm,← dist_eq_norm]
    exact add_le_add (dist_le_pi_dist q z i) (dist_le_pi_dist q z x)
  have eq : (q i-q j)+(q i-q k) = ((q i-z i)-(q j-z j)) + ((q i-z i)-(q k-z k)) := by
    calc
      _ = (q i-q j)+(q i-q k)-((z i-z j)+(z i-z k)) := by rw [zero,sub_zero]
      _ = _ := by abel
  have lim : ‖(q i-q j)+(q i-q k)‖ ≤ 4 * dist q z := by
    rw [eq]
    exact ((norm_add_le _ _).trans (add_le_add (step j) (step k))).trans_eq (by ring)
  exact (pow_le_pow_left₀ (norm_nonneg _) lim 2).trans_eq (by ring)

theorem free_lower_bound {q z : Site → V} (h : Locked released base q) (inj : Function.Injective q)
    (lock : Locked Bond base z) (zi : Function.Injective z) : cost q ≤ 8 * dist q z ^ 2 := by
  have zl : Locked released base z := fun i j e => lock i j e.1
  have exact_length : table z (u,v) = 9 := (lock u v rfl).trans
    ((base_sq u v).trans (by norm_num [sq]))
  have product := (measurement_identity zl zi).symm
  rw [exact_length,sub_self,mul_zero] at product
  obtain ⟨qu,qv⟩ := factors h inj
  obtain ⟨zu,zv⟩ := factors zl zi
  unfold cost
  rcases mul_eq_zero.mp product with x|y
  · rw [x,mul_zero,sq_eq_zero_iff,norm_eq_zero] at zu
    exact (min_le_left _ _).trans (by linarith only [qu,variation q z u a b zu])
  rw [y,mul_zero,sq_eq_zero_iff,norm_eq_zero] at zv
  exact (min_le_right _ _).trans (by linarith only [qv,variation q z v c d zv])

assert_kernel_only free_lower_bound

end TetraStereo.Combinatorics.RingBoundary.Network.Eight
