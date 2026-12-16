import TetraStereo.Combinatorics.UniversalTwistMargin

/-! # When pairwise checks imply one common angular sector -/
namespace TetraStereo.Combinatorics.Universal.Twist
open HexagonStrip
open scoped InnerProductSpace

private theorem no_three {a b c : ℝ} (p : -1/2 < a) (q : -1/2 < b) (r : -1/2 < c)
    (h : a ≤ b) (k : a ≤ c)
    (gram : 1+2*a*b*c = a^2+b^2+c^2) : 0 < b+c := by
  by_contra! le
  have u : |a| < 1/2 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have v : |b| < 1/2 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have w : |c| < 1/2 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have tri : |a*b*c| < 1/2 * (1/2) * (1/2) := by
    rw [abs_mul,abs_mul]
    gcongr
  have small (x : ℝ) (hx : |x| < 1/2) : x^2 < 1/4 := by
    nlinarith only [sq_abs x,abs_nonneg x,hx]
  linarith only [small _ u,small _ v,small _ w,gram,(abs_lt.mp tri).1]

theorem gram_three {axis u v w : V} (ne : axis ≠ 0)
    (a : ⟪axis,u⟫_ℝ = 0) (b : ⟪axis,v⟫_ℝ = 0) (c : ⟪axis,w⟫_ℝ = 0)
    (x : ‖u‖ = 1) (y : ‖v‖ = 1) (z : ‖w‖ = 1) :
    1+2*⟪u,v⟫_ℝ*⟪u,w⟫_ℝ*⟪v,w⟫_ℝ =
    ⟪u,v⟫_ℝ^2 + ⟪u,w⟫_ℝ^2 + ⟪v,w⟫_ℝ^2 := by
  have flat : det u v w = 0 := by
    have g : det u v w • axis + (det axis w v • u + det axis u w • v) =
        det axis u v • w := by
      ext i; fin_cases i <;> simp [det] <;> ring
    rw [planar_resolve ne a b c,add_eq_right] at g
    exact (smul_eq_zero.mp g).resolve_right ne
  have f := HexagonOrbit.mixed_gram u v w u v w
  simp only [flat,real_inner_self_eq_norm_sq,x,y,z,real_inner_comm u v,
    real_inner_comm u w,real_inner_comm v w] at f
  linarith only [f]

variable {ι : Type} [Fintype ι] [Nonempty ι] {axis : V} {U : ι → V} {q : ℝ}

theorem acute_support (ne : axis ≠ 0)
    (norm : ∀ i, ‖U i‖ = 1) (orth : ∀ i, ⟪axis,U i⟫_ℝ = 0)
    (h : ∀ i j, -1/2 < ⟪U i,U j⟫_ℝ) : Support axis U := by
  obtain ⟨⟨x,y⟩,_,least⟩ := Finset.univ.exists_min_image
    (fun z : ι × ι => ⟪U z.1,U z.2⟫_ℝ) Finset.univ_nonempty
  refine ⟨U x+U y,by rw [inner_add_right,orth,orth,add_zero],fun i => ?_⟩
  rw [inner_add_left]
  exact no_three (h x y) (h x i) (h y i)
    (least (x,i) (Finset.mem_univ _)) (least (y,i) (Finset.mem_univ _))
    (gram_three ne (orth x) (orth y) (orth i) (norm x) (norm y) (norm i))

theorem pairs_iff (ne : axis ≠ 0) (norm : ∀ i, ‖U i‖ = 1)
    (orth : ∀ i, ⟪axis,U i⟫_ℝ = 0) (p : 1/4 < q) :
    Align axis U q ↔ ∀ i j, 2*q-1 ≤ ⟪U i,U j⟫_ℝ := by
  refine ⟨fun h i j => (h.pairs norm i j).2,fun h => ?_⟩
  have g (i j) : -1/2 < ⟪U i,U j⟫_ℝ := by linarith [h i j]
  exact (margin ne norm orth).mpr ⟨(acute_support ne norm orth g).anchor,
    fun i j => ⟨by linarith [g i j],h i j⟩⟩

/-- Uniformly better than 45 degrees if and only if every pair agrees strictly. -/
theorem strict_iff (ne : axis ≠ 0) (norm : ∀ i, ‖U i‖ = 1)
    (orth : ∀ i, ⟪axis,U i⟫_ℝ = 0) :
    (∃ q, 1/2 < q ∧ Align axis U q) ↔ ∀ i j, 0 < ⟪U i,U j⟫_ℝ := by
  constructor
  · rintro ⟨q,g,s⟩ i j
    linarith [(s.pairs norm i j).2]
  intro h
  obtain ⟨x,y,s⟩ := (acute_support ne norm orth
    (fun i j => by linarith [h i j])).optimum ne norm orth
  exact ⟨_,by linarith [h x y],s⟩

assert_kernel_only gram_three
assert_kernel_only acute_support
assert_kernel_only pairs_iff
assert_kernel_only strict_iff
end TetraStereo.Combinatorics.Universal.Twist
