import TetraStereo.Combinatorics.UniversalFlipChords

/-!
# Exact projection onto two crossing chord lengths

The entire closed quarter disk is attained, including its axes.
Keep the two chords perpendicular and displace their midpoints on
opposite sides of the plane. All four corner distances along the
perimeter are exactly the common chain length. Each chain is then
filled by laying out its prescribed edges on a straight line.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Chords
open HexagonStrip FlipPlane
noncomputable section

def corners (L u v : ℝ) : Flip.Pose :=
  let z := Real.sqrt (4*L^2-u^2-v^2)/4
  ![!₂[u/2,0,z],!₂[0,v/2,-z],!₂[-u/2,0,z],!₂[0,-v/2,-z]]

theorem corners_cont (L : ℝ) : Continuous (fun uv : ℝ × ℝ => corners L uv.1 uv.2) := by
  apply continuous_pi
  intro i
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro j
  have x : Continuous (fun uv : ℝ × ℝ => uv.1 / 2) := by fun_prop
  have y : Continuous (fun uv : ℝ × ℝ => uv.2 / 2) := by fun_prop
  have z : Continuous (fun uv : ℝ × ℝ => Real.sqrt (4*L^2-uv.1^2-uv.2^2)/4) := by fun_prop
  have nx : Continuous (fun uv : ℝ × ℝ => -uv.1 / 2) := by fun_prop
  have ny : Continuous (fun uv : ℝ × ℝ => -uv.2 / 2) := by fun_prop
  have zero : Continuous (fun _ : ℝ × ℝ => (0:ℝ)) := continuous_const
  fin_cases i <;> fin_cases j <;>
    first | exact x | exact y | exact z | exact nx | exact ny | exact z.neg | exact zero

theorem corners_fit {L u v : ℝ} (h : u^2+v^2 ≤ 4*L^2) :
    Fits (L^2) (L^2) (u^2) (u^2) (v^2) (v^2) (corners L u v) := by
  have w := Real.sq_sqrt (show 0 ≤ 4*L^2-u^2-v^2 by linarith only [h])
  simp only [Fits,Set.Icc_self,Set.mem_singleton_iff,normXYZ]
  simp [corners]
  all_goals
    repeat' apply And.intro
    all_goals linarith only [w]

theorem exact_chords {a b c d : List ℝ} {L u v : ℝ} (h : Quarters a b c d L)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∃ p, Around a b c d p ∧ ‖p 0-p 2‖ = u ∧ ‖p 1-p 3‖ = v) ↔ u^2+v^2 ≤ 4*L^2 := by
  constructor
  · rintro ⟨p,w,e,f⟩
    simpa only [e,f] using budget h w
  intro cap
  obtain ⟨ab,bc,cd,da,ac,bd⟩ := corners_fit cap
  have part {xs : List ℝ} {x y : V} (pos : ∀ t ∈ xs, 0 < t)
      (len : xs.sum = L) (edge : ‖x-y‖^2 ∈ Set.Icc (L^2) (L^2)) : Chain xs x y := by
    apply straight pos (len.symm ▸ h.positive)
    rw [len]
    exact (sq_eq_sq₀ (norm_nonneg _) h.positive.le).mp (le_antisymm edge.2 edge.1)
  obtain ⟨A,B,C,D⟩ := h.lengths
  refine ⟨corners L u v,⟨part ?_ A ab,part ?_ B bc,part ?_ C cd,part ?_ D da⟩,
    (sq_eq_sq₀ (norm_nonneg _) hu).mp (le_antisymm ac.2 ac.1),
    (sq_eq_sq₀ (norm_nonneg _) hv).mp (le_antisymm bd.2 bd.1)⟩
  all_goals intro t ht; exact h.entries _ (by simp [ht])

assert_kernel_only corners_cont
assert_kernel_only corners_fit
assert_kernel_only exact_chords

end
end TetraStereo.Combinatorics.Universal.Flip.Chords
