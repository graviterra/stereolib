import TetraStereo.Combinatorics.UniversalRingNetworkEightResidualRepair
import TetraStereo.Combinatorics.UniversalRingNetworkEightEmbedBall

/-!
# Near the reference the nearest correction is an embedding

The hypothesis uses a ball of measured tables. The output correction
is in the original coordinates of the given placement. A registration
is used only to verify that all the bars remain disjoint away from
their prescribed common endpoints.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Eight
open HexagonStrip Flex UniversalStereo.Path Site Filter Topology Set

theorem embedded_correction :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : Site → V, table q ∈ Metric.ball (table base) δ →
      Locked released base q → Embedded q ∧
      ∃ z, Embedded z ∧ Correction q z ∧ (z u = q u ∨ z v = q v) ∧
        2 * dist q z ^ 2 = cost q ∧ dist q z ^ 4 ≤ 18 * (table q (u,v) - 9) := by
  obtain ⟨ε,epos,sub⟩ := Metric.mem_nhds_iff.mp
    (show {z | Embedded z} ∈ 𝓝 base from embedded_near)
  have half := half_pos epos
  obtain ⟨δ,dpos,reg⟩ := registration_window u (p := base) (Metric.ball_mem_nhds base half)
  refine ⟨min δ ((ε/2)^4/18),lt_min dpos (by positivity),?_⟩
  intro q near lock
  obtain ⟨small,tight⟩ := lt_min_iff.mp (Metric.mem_ball.mp near)
  obtain ⟨t,inside,eq⟩ := reg q (Metric.mem_ball.mpr small)
  have good : Embedded q := Embedded.transport
    (show Embedded t from sub (Metric.ball_subset_ball (half_le_self epos.le) inside)) eq
  obtain ⟨z,corr,one,exactCost,bound⟩ := correction lock good.1
  refine ⟨good,z,?_,corr,one,exactCost,bound⟩
  have err : table q (u,v) - 9 < (ε/2)^4/18 := by
    have e := (dist_le_pi_dist (table q) (table base) (u,v)).trans_lt tight
    rw [Real.dist_eq,base_sq] at e
    norm_num [sq] at e
    exact (le_abs_self _).trans_lt e
  have move : dist q z < ε/2 := by
    by_contra! le
    have hi := (pow_le_pow_left₀ half.le le 4).trans bound
    linarith only [hi,err]
  obtain ⟨T,f⟩ := (motion_iff (p := q) (q := t)).mp (fun i j => congrFun eq.symm (i,j))
  have shift : dist (T ∘ z) t < ε/2 := by
    apply (dist_pi_lt_iff half).mpr
    intro i
    rw [Function.comp_apply,← f,T.dist_eq,dist_comm]
    exact (dist_le_pi_dist q z i).trans_lt move
  have close : T ∘ z ∈ Metric.ball base ε := by
    have e := (dist_triangle (T ∘ z) t base).trans_lt
      (add_lt_add shift (Metric.mem_ball.mp inside))
    rw [add_halves] at e
    exact Metric.mem_ball.mpr e
  apply Embedded.transport (show Embedded (T ∘ z) from sub close)
  funext ⟨i,j⟩
  simp only [table,Function.comp_apply,← dist_eq_norm,T.dist_eq]

assert_kernel_only embedded_correction

end TetraStereo.Combinatorics.RingBoundary.Network.Eight
