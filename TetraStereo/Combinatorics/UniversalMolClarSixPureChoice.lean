import TetraStereo.Combinatorics.UniversalMolClarSixPureCoordinates

/-! # Which single scalar recovers every real target?

The compression of the query must be sensitive to the real
coherence and insensitive to the imaginary one. Necessity
already holds at one fixed normalized real ray, even when
only normalized pure matching rivals are considered.
-/
namespace TetraStereo.Clar.Patch50.Rigidity
open Six Quantum Inertia Support
open scoped Classical ComplexConjugate
noncomputable section

def Uniform (L : Reading) :=
  ∀ {r : ℕ} (f : State → ℂ) (A : Ens State r), RealRay f → Drawn G.edge (vector f) →
    TotalSinglet A → SameZ (vector f) A → L (gram (vector f)) = L (gram A) →
    gram (vector f) = gram A

def AtPoint (L : Reading) :=
  ∀ g : State → ℂ, Drawn G.edge (vector g) → energy (vector g) = 1 →
    SameZ (Circle.ensemble 1) (vector g) →
    L (gram (Circle.ensemble 1)) = L (gram (vector g)) →
    gram (Circle.ensemble 1) = gram (vector g)

variable {L : Reading}

theorem uniform_of_slopes (e : realSlope L ≠ 0) (n : imagSlope L = 0) : Uniform L := by
  intro r f A u d t z l
  by_contra k
  have q := (criterion u d).mp ⟨r,A,t,z,k⟩
  obtain ⟨x,y,_,_,rfl⟩ := q
  obtain ⟨w,_,v⟩ := subset_disk t z
  rw [state_gram,v,response_iff,n,mul_zero,mul_zero,add_zero,add_zero] at l
  have g := (disk_products (state_gram x y) v).mpr (mul_right_cancel₀ e l)
  exact k (ray_singlet u d t z (products_iff.mp g _ (extra_real 7)))

theorem Uniform.point (h : Uniform L) : AtPoint L := by
  intro g d _ z e
  have u : RealRay (Circle.psi 1) := ⟨1,by simp,fun x => by
    simp only [one_mul]; exact Circle.real_rays.1 x⟩
  exact h _ _ u (circle_drawn _) d.singlet z e

theorem AtPoint.unique (h : AtPoint L) {u : ℂ} (k : Complex.normSq u = 1)
    (e : u.re * realSlope L + u.im * imagSlope L = realSlope L) : 1 = u := by
  have a : u * conj u = 1 := by rw [mul_comm,←Complex.normSq_eq_conj_mul_self,k];norm_num
  have v : L (gram (Circle.ensemble 1)) = L (gram (Circle.ensemble u)) := by
    rw [response_circle,response_circle L u,k]
    simp only [map_one,Complex.one_re,Complex.one_im]
    linear_combination -(8/23) * e
  have t := h (Circle.psi u) (circle_drawn u) (Circle.normalization _ a).2
    (Circle.same_coordinates (by simp) a) v
  change gram (Circle.ensemble 1) = gram (Circle.ensemble u) at t
  rw [circle_gram,circle_gram,map_one,k] at t
  exact mul_left_cancel₀ (by norm_num : (8/23 : ℂ) ≠ 0) (block_inj _ _ t)

theorem reflect (a b : ℝ) (n : b ≠ 0) :
    ∃ u : ℂ, Complex.normSq u = 1 ∧ u.re * a + u.im * b = a ∧ 1 ≠ u := by
  have k : a^2 + b^2 ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero n)).ne'
  let x := (a^2 - b^2) / (a^2 + b^2)
  let y := (2*a*b) / (a^2 + b^2)
  refine ⟨⟨x,y⟩,?_,?_,?_⟩
  · rw [Complex.normSq_apply]
    change x*x+y*y = 1
    unfold x y
    field_simp
    ring
  · change x*a+y*b = a
    unfold x y
    field_simp
    ring
  intro h
  have j : 1 = x := congrArg Complex.re h
  have r := (eq_div_iff k).mp j
  nlinarith [sq_pos_of_ne_zero n]

theorem AtPoint.slopes (h : AtPoint L) : realSlope L ≠ 0 ∧ imagSlope L = 0 := by
  constructor
  · intro e
    have t := h.unique (u := -1) (by simp) (by simp [e])
    norm_num at t
  by_contra n
  obtain ⟨u,k,e,v⟩ := reflect (realSlope L) (imagSlope L) n
  exact v (h.unique k e)

theorem uniform_iff : Uniform L ↔ realSlope L ≠ 0 ∧ imagSlope L = 0 :=
  ⟨fun h => h.point.slopes,fun h => uniform_of_slopes h.1 h.2⟩

theorem one_point : Uniform L ↔ AtPoint L :=
  ⟨Uniform.point,fun h => uniform_iff.mpr h.slopes⟩

theorem calibrated_uniform : Uniform (test true) :=
  uniform_iff.mpr (by
    obtain ⟨_,_,r,i⟩ := test_slopes true
    norm_num [r,i])

assert_kernel_only uniform_iff
assert_kernel_only one_point
assert_kernel_only calibrated_uniform
end
end TetraStereo.Clar.Patch50.Rigidity
