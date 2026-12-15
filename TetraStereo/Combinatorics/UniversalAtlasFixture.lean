import TetraStereo.Combinatorics.UniversalAtlasFixtureData

/-!
# Exact completion of the two tetrahedra and rational replays

The five-site data have two completions, selected by relative hand.
For separate E/Z and segment checks we use a unit square in cyclic
order. Its other two vertices are on the same side of a side axis
and on opposite sides of a diagonal axis.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas.Fixture
open HexagonStrip
open scoped InnerProductSpace

def square : Fin 4 → Fin 4 → ℚ :=
  ![![0,1,2,1], ![1,0,1,2], ![2,1,0,1], ![1,2,1,0]]

#guard (wordM square [.alkene 3 0 1 2 .Z,.alkene 1 0 2 3 .E,.disjoint 0 1 2 3]).out
#guard !(wordM square [.alkene 3 0 1 2 .E]).out
#guard !(wordM square [.disjoint 0 2 1 3]).out
#guard !(wordM square [.hand 0 1 2 3 .positive]).out

noncomputable def pose (z : ℝ) : Label → V :=
  ![!₂[0,0,0],!₂[1,0,0],!₂[0,1,0],!₂[1,1,2],!₂[2,0,z]]

theorem pose_table (z : ℝ) (hz : z^2 = 9) (i j : Label) :
    ‖pose z i-pose z j‖^2 = table (15-4*z) i j := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  fin_cases i <;> fin_cases j <;> norm_num [pose,table,Fin.sum_univ_succ]
  all_goals nlinarith only [hz]

theorem pose_injective (z : ℝ) : Function.Injective (pose z) := by
  intro i j h
  have a := congrArg (fun v : V => v 0) h
  have b := congrArg (fun v : V => v 1) h
  fin_cases i <;> fin_cases j <;>
    first | rfl | solve | norm_num [pose] at a | norm_num [pose] at b

private theorem lift_word (u : ℚ) (s t : Sense) (z : ℝ)
    (hz : z^2 = 9) (eq : 15-4*z = (u:ℝ))
    (ok : (wordM (D u) (cs s t)).out = true) :
    Global (table (u:ℝ)) (cs s t) := by
  have tab (i j : Label) : ‖pose z i-pose z j‖^2 = table (u:ℝ) i j := by
    rw [pose_table z hz,eq]
  have rat (i j : Label) : ‖pose z i-pose z j‖^2 = (D u i j:ℝ) :=
    (tab i j).trans (table_cast u i j).symm
  rcases (wordM_iff rat _).mp ok with pos | neg
  · exact ⟨pose z,tab,pose_injective z,pos⟩
  exact ⟨-pose z,fun i j => (neg_distance (pose z) i j).trans (tab i j),
    fun _ _ h => pose_injective z (neg_injective h),neg⟩

/-- In real space the prescribed two hands fix the missing distance
uniquely. Reversing both hands leaves that distance unchanged. -/
theorem global_iff (u : ℝ) (s t : Sense) :
    Global (table u) (cs s t) ↔ u = if s = t then 3 else 27 := by
  constructor
  · rintro ⟨p,h,_,ok⟩
    have a : s.accepts (volumeAt 0 p 1 2 3) := ok (.hand 0 1 2 3 s) (by simp [cs])
    have b : t.accepts (volumeAt 0 p 1 2 4) := ok (.hand 0 1 2 4 t) (by simp [cs])
    have e := (invariants h).2.2
    have sign : (if s = t then 0 < (15-u)/2 else (15-u)/2 < 0) := by
      rw [← e]
      cases s <;> cases t <;> simp only [Sense.accepts] at a b <;>
        simp [mul_pos_iff,mul_neg_iff,a,b]
    rcases possibilities h with rfl | rfl <;> split_ifs at * <;> norm_num at *
  rintro rfl
  cases s <;> cases t
  · simpa using lift_word 3 .positive .positive 3 (by norm_num) (by norm_num) words.1
  · simpa using lift_word 27 .positive .negative (-3) (by norm_num) (by norm_num) words.2.2.2
  · simpa using lift_word 27 .negative .positive (-3) (by norm_num) (by norm_num)
      (by decide +kernel)
  simpa using lift_word 3 .negative .negative 3 (by norm_num) (by norm_num)
    (by decide +kernel)

theorem table_iff (u : ℝ) :
    (∃ p : Label → V, ∀ i j, ‖p i-p j‖^2 = table u i j) ↔ u = 3 ∨ u = 27 := by
  constructor
  · rintro ⟨_,h⟩
    exact possibilities h
  rintro (rfl | rfl)
  · exact ⟨pose 3,fun i j => by rw [pose_table 3 (by norm_num)]; norm_num⟩
  exact ⟨pose (-3),fun i j => by rw [pose_table (-3) (by norm_num)]; norm_num⟩

assert_kernel_only pose_table
assert_kernel_only pose_injective
assert_kernel_only global_iff
assert_kernel_only table_iff
end TetraStereo.Combinatorics.UniversalStereo.Atlas.Fixture
