import TetraStereo.Combinatorics.UniversalMolFluxDepthRing

/-!
# Which rings share the projection and all edge lengths?

The drawing labels every site distinctly apart from the two shared
ends. Joining the ends and matching all spatial bond lengths are
exactly the endpoint equations and the unsigned unit jumps.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring
open HexagonStrip
variable {n i j : ℕ}

private theorem left_injective
    (hx : side i = side j)
    (hy : side i * (((i+1)/2 : ℕ) : ℝ) = side j * (((j+1)/2 : ℕ) : ℝ)) :
    i = j := by
  have nz : side j ≠ 0 := by unfold side; split <;> norm_num
  rw [hx] at hy
  have eq : (i+1)/2 = (j+1)/2 := by exact_mod_cast mul_left_cancel₀ nz hy
  unfold side at hx
  split_ifs at hx <;> first | omega | norm_num at hx

private theorem interior_x {b : Bool}
    (inside : ¬ (i = 0 ∨ i = top n)) : (drawing n i b).1 ≠ 2 := by
  cases b <;> simp [drawing,inside,side]
  split <;> norm_num

theorem drawing_eq_iff (n i j : ℕ) (b c : Bool) :
    drawing n i b = drawing n j c ↔ i = j ∧ (b = c ∨ i = 0 ∨ i = top n) := by
  constructor
  · intro eq
    by_cases a : i = 0 ∨ i = top n
    · by_cases d : j = 0 ∨ j = top n
      · have e := congrArg Prod.snd eq
        exact ⟨by simpa [drawing,a,d] using e,Or.inr a⟩
      have e := congrArg Prod.fst eq
      exact False.elim (interior_x (b := c) d (by simpa [drawing,a] using e.symm))
    by_cases d : j = 0 ∨ j = top n
    · have e := congrArg Prod.fst eq
      exact False.elim (interior_x (b := b) a (by simpa [drawing,d] using e))
    cases b <;> cases c
    · simp [drawing,a,d] at eq
      exact ⟨left_injective eq.1 eq.2,Or.inl rfl⟩
    · have e : side i = 3 := by simpa [drawing,a,d] using congrArg Prod.fst eq
      unfold side at e
      split at e <;> norm_num at e
    · have e : side j = 3 := by simpa [drawing,a,d] using congrArg Prod.fst eq.symm
      unfold side at e
      split at e <;> norm_num at e
    exact ⟨by simpa [drawing,a,d] using eq,Or.inl rfl⟩
  rintro ⟨rfl,h|h⟩
  · rw [h]
  simp [drawing,h]

theorem place_eq_iff (n i j : ℕ) (b c : Bool) (z : Profile) :
    place n z i b = place n z j c ↔ drawing n i b = drawing n j c ∧ z i b = z j c := by
  constructor
  · intro eq
    exact ⟨Prod.ext (congrArg (fun v : V => v 0) eq) (congrArg (fun v : V => v 1) eq),
      congrArg (fun v : V => v 2) eq⟩
  rintro ⟨same,depth⟩
  simp only [place,lift,same,depth]

theorem sites_iff {z : Profile} (h : joins n z) (i j : ℕ) (b c : Bool) :
    place n z i b = place n z j c ↔ i = j ∧ (b = c ∨ i = 0 ∨ i = top n) := by
  rw [place_eq_iff,drawing_eq_iff]
  refine and_iff_left_of_imp ?_
  rintro ⟨rfl,rfl|rfl|rfl⟩
  · rfl
  · cases b <;> cases c <;> simp [h.1]
  cases b <;> cases c <;> simp [h.2]

def spatialBonds (n : ℕ) (z : Profile) : Prop :=
  ∀ i, i < top n → ∀ b,
    ‖place n z (i+1) b - place n z i b‖ =
    ‖place n rising (i+1) b - place n rising i b‖

def closedEnds (n : ℕ) (z : Profile) : Prop :=
  place n z 0 false = place n z 0 true ∧
  place n z (top n) false = place n z (top n) true

theorem spatialBonds_iff (n : ℕ) (z : Profile) :
    spatialBonds n z ↔ units n z := by
  unfold spatialBonds units
  refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun b => ?_
  have sq (w : Profile) : ‖place n w (i+1) b - place n w i b‖ ^ 2 =
      ((drawing n (i+1) b).1 - (drawing n i b).1)^2 +
      ((drawing n (i+1) b).2 - (drawing n i b).2)^2 +
      (w (i+1) b - w i b)^2 :=
    lift_length (fun j => drawing n j b) (fun j => w j b) i (i+1)
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),sq,sq,add_right_inj]
  simp [rising]

theorem closedEnds_iff (n : ℕ) (z : Profile) : closedEnds n z ↔ joins n z := by
  simp [closedEnds,place_eq_iff,drawing_eq_iff,joins]

theorem closed_bonds_iff (n : ℕ) (z : Profile) :
    closedEnds n z ∧ spatialBonds n z ↔ joins n z ∧ units n z := by
  rw [closedEnds_iff,spatialBonds_iff]

assert_kernel_only drawing_eq_iff
assert_kernel_only place_eq_iff
assert_kernel_only sites_iff
assert_kernel_only spatialBonds_iff
assert_kernel_only closedEnds_iff
assert_kernel_only closed_bonds_iff

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring
