import TetraStereo.Combinatorics.UniversalRingNetworkEightResidualEmbedded
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Translating an exact repair halves the maximum displacement

If one site moved, the translated repair puts its new position halfway
back. Every other site moves just as far in the opposite direction.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Eight
open HexagonStrip Filter Topology Set
open Universal.Choice.Orbit Equiv Recover Flex

open Site
variable {q z : Site → V}

private theorem recenter (k : Site) (fix : ∀ i, i ≠ k → z i = q i) :
    ∃ w : Site → V, table w = table z ∧ (Function.Injective z → Function.Injective w) ∧
      dist q w = dist q z / 2 := by
  let M := midpoint ℝ (q k) (z k)
  let w := fun i => z i - z k + M
  have d : dist q z = dist (q k) (z k) := by
    refine le_antisymm ((dist_pi_le_iff dist_nonneg).mpr ?_) (dist_le_pi_dist _ _ _)
    intro i
    by_cases t : i = k
    · exact le_of_eq (by rw [t])
    rw [fix i t,dist_self]
    exact dist_nonneg
  have cost' (i : Site) : dist (q i) (w i) = dist (q k) (z k) / 2 := by
    by_cases t : i = k
    · subst i
      simp only [w,sub_self,zero_add,M,dist_left_midpoint,Real.norm_eq_abs,abs_of_pos
        (by norm_num : (0:ℝ)<2)]
      ring
    calc
      _ = dist (z i - z k + z k) (z i - z k + M) := by rw [sub_add_cancel,← fix i t]
      _ = dist (z k) M := dist_add_left _ _ _
      _ = _ := by
        rw [show M = midpoint ℝ (q k) (z k) from rfl,dist_right_midpoint]
        norm_num
        ring
  refine ⟨w,?_,fun inj _ _ eq => inj (sub_left_inj.mp (add_right_cancel eq)),?_⟩
  · funext ⟨i,j⟩
    simp only [table,w,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right]
  rw [d]
  exact le_antisymm ((dist_pi_le_iff (by positivity)).mpr fun i => (cost' i).le)
    ((cost' k).symm.le.trans (dist_le_pi_dist _ _ k))

theorem half_repair (c : Correction q z) (move : z u = q u ∨ z v = q v)
    (eq : 2 * dist q z ^ 2 = cost q) :
    ∃ w, Locked Bond base w ∧ Function.Injective w ∧ table w = table z ∧
      dist q w = dist q z / 2 ∧ 8 * dist q w ^ 2 = cost q := by
  obtain ⟨k,h⟩ : ∃ k, ∀ i, i ≠ k → z i = q i := by
    rcases move with e|e
    · refine ⟨v,fun i t => ?_⟩
      by_cases l : i = u
      · rwa [l]
      exact c.2.2 i l t
    refine ⟨u,fun i t => ?_⟩
    by_cases l : i = v
    · rwa [l]
    exact c.2.2 i t l
  obtain ⟨w,t,inj,d⟩ := recenter k h
  refine ⟨w,fun i j bnd => (congrFun t (i,j)).trans (c.1 i j bnd),inj c.2.1,t,d,?_⟩
  rw [d,← eq]
  ring

assert_kernel_only half_repair

end TetraStereo.Combinatorics.RingBoundary.Network.Eight
