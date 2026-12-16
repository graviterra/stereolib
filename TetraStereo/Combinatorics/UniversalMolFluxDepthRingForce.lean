import TetraStereo.Combinatorics.UniversalMolFluxDepthRingForceCross

/-!
# Clearance forces a single sign on the interior depth steps

If the two middle steps in a block of four reverse direction, any
further reversal at either end makes two midpoints coincide. With
neither further reversal the outer steps meet at the thirds crossing.
The interior vertices consequently form a unit arithmetic progression.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring

variable {n i : ℕ} {z : Profile}

private theorem no_reversal {a b c d e : ℝ}
    (h₁ : (b-a)^2 = 1) (h₂ : (c-b)^2 = 1)
    (h₃ : (d-c)^2 = 1) (h₄ : (e-d)^2 = 1)
    (left : a+b ≠ c+d) (right : b+c ≠ d+e) (outer : a+2*b ≠ 2*d+e) :
    c-b = d-c := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h₂.trans h₃.symm) with same|turn
  · exact same
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h₁.trans h₂.symm) with first|first
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h₄.trans h₃.symm) with last|last
    · exact (outer (by linarith)).elim
    exact (right (by linarith)).elim
  exact (left (by linarith)).elim

theorem forced_step (u : units n z) (c : clear n (place n z))
    (hi : 1 ≤ i) (last : i+3 < 2*n) :
    z (i+2) false - z (i+1) false = z (i+3) false - z (i+2) false :=
  no_reversal (u i (by unfold top; omega) false) (u (i+1) (by unfold top; omega) false)
    (u (i+2) (by unfold top; omega) false) (u (i+3) (by unfold top; omega) false)
    (avoid_two c hi (by omega)) (avoid_two c (i:=i+1) (by omega) (by omega))
    (avoid_three c hi last)

theorem forced_sign (u : units n z) (c : clear n (place n z))
    (lo : 2 ≤ i) (hi : i+1 < 2*n) :
    z (i+1) false - z i false = z 3 false - z 2 false := by
  induction i,lo using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact (forced_step u c (i:=k) (by omega) (by omega)).symm.trans (ih (by omega))

theorem forced_affine (u : units n z) (c : clear n (place n z))
    (lo : 2 ≤ i) (hi : i < 2*n) :
    z i false = z 2 false + ((i:ℝ)-2) * (z 3 false - z 2 false) := by
  induction i,lo using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have e := forced_sign u c hj hi
    push_cast
    linarith [ih (by omega)]

theorem lower_sharp {n : ℕ} {z : Profile} (hn : 3 ≤ n)
    (u : units n z) (c : clear n (place n z)) :
    2*n-2 ≤ (levels n z).card := by
  have ne : z 3 false - z 2 false ≠ 0 := by
    intro e
    have h : (z 3 false - z 2 false)^2 = 1 := u 2 (by unfold top; omega) false
    simp [e] at h
  let f (j : ℕ) := z (j+2) false
  have inj : Set.InjOn f (Finset.range (2*n-2)) := by
    intro i hi j hj h
    have a := Finset.mem_range.mp hi
    have b := Finset.mem_range.mp hj
    unfold f at h
    rw [forced_affine u c (i:=i+2) (by omega) (by omega),
      forced_affine u c (i:=j+2) (by omega) (by omega)] at h
    have eq := sub_left_inj.mp (mul_right_cancel₀ ne (add_left_cancel h))
    exact Nat.add_right_cancel (show i+2 = j+2 by exact_mod_cast eq)
  have sub : (Finset.range (2*n-2)).image f ⊆ levels n z := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    have h := Finset.mem_range.mp hj
    exact Finset.mem_image.mpr ⟨(j+2,false),by simp [top]; omega,rfl⟩
  simpa only [Finset.card_image_iff.mpr inj,Finset.card_range] using Finset.card_le_card sub

assert_kernel_only forced_step
assert_kernel_only forced_sign
assert_kernel_only forced_affine
assert_kernel_only lower_sharp

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring
