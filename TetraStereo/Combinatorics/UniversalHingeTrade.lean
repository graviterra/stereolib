import TetraStereo.Combinatorics.UniversalHingeSix
import TetraStereo.Combinatorics.UniversalHingeArc

/-!
# A sharp bend versus junction clearance law

There are 15 actual sites, of which only the original six bear the
clearance bound. All nine private atoms carry an angle window and two
unit bonds each. A straight bridge is excluded even at large tolerance.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge.Tolerance
open HexagonStrip
noncomputable section

def Clear (δ : ℚ) (s : ℝ) := ∃ p, Linkage.Drawing (biclique.map (tol δ)) p ∧
  ∀ i j, i ≠ j → s ≤ ‖p i-p j‖^2

variable {δ : ℚ} {s : ℝ}

theorem Clear.weaken {r : ℝ} (h : Clear δ r) (le : s ≤ r) : Clear δ s := by
  obtain ⟨p,d,a⟩ := h
  exact ⟨p,d,fun i j n => le.trans (a i j n)⟩

theorem Clear.positive (h : Clear δ s) : 0 < δ := by
  obtain ⟨p,d,_⟩ := h
  exact (biclique_iff δ).mp ⟨p,d⟩

theorem Clear.bounds (h : Clear δ s) (hs : 0 ≤ s) :
    ∃ p q : Fin 3 → V,
    (∀ i j, i ≠ j → Real.sqrt s ≤ ‖p i-p j‖) ∧
    (∀ i j, i ≠ j → Real.sqrt s ≤ ‖q i-q j‖) ∧
    (∀ i j, s ≤ ‖p i-q j‖^2) ∧
    ∀ i j, ‖p i-q j‖ < 2 ∧
      ‖p i-q j‖^2 ∈ Set.Icc (8/3-2*(δ:ℝ)) (8/3+2*(δ:ℝ)) := by
  obtain ⟨p,d,r⟩ := h
  have same (b : Bool) (i j : Fin 3) (n : i ≠ j) : Real.sqrt s ≤ ‖p (b,i)-p (b,j)‖ :=
    le_of_sq_le_sq (by rw [Real.sq_sqrt hs]; exact r _ _ (by simp [n])) (norm_nonneg _)
  refine ⟨fun i => p (false,i),fun i => p (true,i),same _,same _,fun i j => r _ _ (by simp),?_⟩
  intro i j
  have ok := ((Linkage.drawing_iff _ _).mp d).2 (tol δ ((false,i),(true,j)))
    (List.mem_map.mpr ⟨_,biclique_mem i j,rfl⟩)
  exact ((span_iff ..).mp ok).2

theorem Clear.small (h : Clear δ s) (hs : 0 ≤ s) (cap : δ ≤ 4/21) :
    s ≤ 4*Real.sqrt ((8/3+2*(δ:ℝ))*δ)-4*(δ:ℝ) := by
  have pos : (0:ℝ) < δ := Rat.cast_pos.mpr h.positive
  have endpt : (δ:ℝ) ≤ ((4/21:ℚ):ℝ) := Rat.cast_le.mpr cap
  push_cast at endpt
  obtain ⟨p,q,a,b,_,m⟩ := h.bounds hs
  let R := Real.sqrt (8/3+2*(δ:ℝ))
  let t := 2*Real.sqrt (δ:ℝ)
  have rp : 0 ≤ R := Real.sqrt_nonneg _
  have r : R^2 = 8/3+2*(δ:ℝ) := Real.sq_sqrt (by positivity)
  have t2 : t^2 = 4*(δ:ℝ) := by unfold t; rw [mul_pow,Real.sq_sqrt pos.le]; ring
  have width : R^2-t^2 = 8/3-2*(δ:ℝ) := by linarith
  have z := Gap.shell p q R t _ (Real.sqrt_nonneg s) (by unfold t; positivity) (by nlinarith)
    (fun i j => by rw [width,r]; exact (m i j).2) a b
  rw [Real.sq_sqrt hs,t2] at z
  rw [Real.sqrt_mul (by positivity)]
  unfold R t at z
  linarith only [z]

theorem Clear.mid (h : Clear δ s) (hs : 0 ≤ s) :
    s ≤ 3*(8/3+2*(δ:ℝ))/4 := by
  have pos : (0:ℝ) < δ := Rat.cast_pos.mpr h.positive
  obtain ⟨p,q,a,b,d,m⟩ := h.bounds hs
  let R := Real.sqrt (8/3+2*(δ:ℝ))
  have r : R^2 = 8/3+2*(δ:ℝ) := Real.sq_sqrt (by positivity)
  have z := Gap.global p q R _ (Real.sqrt_nonneg s) (Real.sqrt_nonneg _)
    (fun i j => by rw [Real.sq_sqrt hs,r]; exact ⟨d i j,(m i j).2.2⟩) a b
  rwa [Real.sq_sqrt hs,r] at z

theorem Clear.strict (h : Clear δ s) (hs : 0 ≤ s) : s < 3 := by
  obtain ⟨p,q,a,b,d,m⟩ := h.bounds hs
  obtain ⟨e,_,le⟩ := Finset.exists_max_image Finset.univ (fun k : Fin 3 × Fin 3 =>
    ‖p k.1-q k.2‖) Finset.univ_nonempty
  let R := ‖p e.1-q e.2‖
  have hr : R < 2 := (m _ _).1
  have pos : 0 ≤ R := norm_nonneg _
  have z := Gap.global p q R _ (Real.sqrt_nonneg s) pos (fun i j => by
    rw [Real.sq_sqrt hs]
    exact ⟨d i j,pow_le_pow_left₀ (norm_nonneg _) (le (i,j) (Finset.mem_univ _)) 2⟩) a b
  rw [Real.sq_sqrt hs] at z
  nlinarith

theorem clearance_iff (δ : ℚ) (s : ℝ) (hs : 0 ≤ s) :
    Clear δ s ↔ 0 < δ ∧
    if δ ≤ 4/21 then s ≤ 4*Real.sqrt ((8/3+2*(δ:ℝ))*δ)-4*(δ:ℝ)
    else if δ < 2/3 then s ≤ 3*(8/3+2*(δ:ℝ))/4
    else s < 3 := by
  split_ifs with cap hi
  · exact ⟨fun h => ⟨h.positive,h.small hs cap⟩,
      fun h => Clear.weaken (arc_clearance δ h.1 cap) h.2⟩
  · exact ⟨fun h => ⟨h.positive,h.mid hs⟩,
      fun h => Clear.weaken (arc_saturated δ (not_le.mp cap).le hi) h.2⟩
  exact ⟨fun h => ⟨h.positive,h.strict hs⟩,fun h => arc_open δ (not_lt.mp hi) s h.2⟩

assert_kernel_only Clear.small
assert_kernel_only Clear.mid
assert_kernel_only Clear.strict
assert_kernel_only clearance_iff
end
end TetraStereo.Combinatorics.Universal.Hinge.Tolerance
