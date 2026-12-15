import TetraStereo.Combinatorics.UniversalAtlasHeight

/-!
# Two triangles can determine an unmeasured pair

For each triangle, its three distances to each endpoint determine two
candidates for the missing squared distance. If one triangle separates
the two sites strictly and the other puts them strictly on the same
side in a given realization, their only common candidate is the one
in that realization. No distance between the triangles is needed.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path
open HexagonStrip Atlas.Height
open scoped InnerProductSpace

private theorem area_strict (u v w : V) (nz : det u v w ≠ 0) :
    0 < ⟪u,u⟫_ℝ * ⟪v,v⟫_ℝ - ⟪u,v⟫_ℝ * ⟪v,u⟫_ℝ := by
  let A := u 1*v 2-u 2*v 1
  let B := u 2*v 0-u 0*v 2
  let C := u 0*v 1-u 1*v 0
  have eq : ⟪u,u⟫_ℝ * ⟪v,v⟫_ℝ - ⟪u,v⟫_ℝ * ⟪v,u⟫_ℝ = A^2+B^2+C^2 := by
    simp [PiLp.inner_apply,Fin.sum_univ_succ,A,B,C,EuclideanSpace.norm_sq_eq]
    ring
  rw [eq]
  by_contra! nonpos
  have ax : A = 0 := sq_eq_zero_iff.mp (by nlinarith only [nonpos,sq_nonneg A,sq_nonneg B,sq_nonneg C])
  have bx : B = 0 := sq_eq_zero_iff.mp (by nlinarith only [nonpos,sq_nonneg A,sq_nonneg B,sq_nonneg C])
  have cx : C = 0 := sq_eq_zero_iff.mp (by nlinarith only [nonpos,sq_nonneg A,sq_nonneg B,sq_nonneg C])
  apply nz
  calc
    _ = A*w 0+B*w 1+C*w 2 := by unfold A B C det; ring
    _ = 0 := by rw [ax,bx,cx]; ring

variable {I : Type} {p q : I → V} {a b c d e f x y : I}

def Five (p q : I → V) (a b c x y : I) :=
  ∀ i ∈ [a,b,c], ∀ j ∈ [a,b,c,x,y], table p i j = table q i j

theorem two_values (h : Five p q a b c x y) (nz : vol p a b c x ≠ 0) :
    table p x y = table q x y ∨
      area p a b c * (table q x y - table p x y) = 4 * (vol p a b c x * vol p a b c y) := by
  classical
  let S := [a,b,c,x,y]
  let g := fun i => if i ∈ S then i else a
  have fixes (i) (h : i ∈ S) : g i = i := if_pos h
  have localRows : Rows a b c (p ∘ g) (q ∘ g) := by
    intro i hi j
    have gj : g j ∈ S := by unfold g; split <;> simp_all [S]
    have gi : g i = i := fixes i (by simp [S] at hi ⊢; tauto)
    change table p (g i) (g j) = table q (g i) (g j)
    rw [gi]
    exact h i hi _ gj
  have areaPos : 0 < area (p ∘ g) a b c := by
    apply area_strict _ _ (p x - p a)
    simpa [fixes,S,vol,volumeAt] using nz
  have sqs : (vol (p ∘ g) a b c x * vol (p ∘ g) a b c y)^2 =
      (vol (q ∘ g) a b c x * vol (q ∘ g) a b c y)^2 := by
    rw [mul_pow,mul_pow,localRows.squared,localRows.squared]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sqs with same | opposite
  · left
    simpa [table,fixes,S] using localRows.entry areaPos x y same
  right
  have delta := localRows.delta x y
  rw [neg_eq_iff_eq_neg.mp opposite.symm] at delta
  simp [table,vol,volumeAt,area,gram,fixes,S] at delta ⊢
  linarith only [delta]

theorem triangles_pin (first : Five p q a b c x y) (second : Five p q d e f x y)
    (same : 0 < vol p a b c x * vol p a b c y)
    (apart : vol p d e f x * vol p d e f y < 0) :
    table p x y = table q x y := by
  have nz := left_ne_zero_of_mul same.ne'
  have nz' := left_ne_zero_of_mul apart.ne
  rcases two_values first nz with eq | u
  · exact eq
  rcases two_values second nz' with eq | v
  · exact eq
  have one : 0 < area p a b c := area_strict _ _ _ nz
  have two : 0 < area p d e f := area_strict _ _ _ nz'
  have pos : 0 < table q x y - table p x y := by
    rw [← mul_pos_iff_of_pos_left one,u]
    exact mul_pos (by norm_num) same
  exact (not_lt.mpr (mul_pos two pos).le (v.trans_lt (mul_neg_of_pos_of_neg (by norm_num) apart))).elim


theorem exhaustive_pair {r : I → V} (h : Five p q a b c x y) (k : Five p r a b c x y)
    (nz : vol p a b c x ≠ 0) (ne : table p x y ≠ table r x y) :
    table p x y = table q x y ∨ table r x y = table q x y := by
  rcases two_values h nz with eq | eq
  · exact .inl eq
  have alt := (two_values k nz).resolve_left ne
  have pos : 0 < area p a b c := area_strict _ _ _ nz
  exact .inr (sub_left_injective (b := table p x y)
    (mul_left_cancel₀ pos.ne' (alt.trans eq.symm)))

assert_kernel_only exhaustive_pair
assert_kernel_only two_values
assert_kernel_only triangles_pin
end TetraStereo.Combinatorics.UniversalStereo.Path
