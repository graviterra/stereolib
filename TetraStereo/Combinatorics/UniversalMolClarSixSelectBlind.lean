import TetraStereo.Combinatorics.UniversalMolClarSixSelectDisk

/-! # Every scalar misses an antipodal pair in every nontrivial disk
-/
namespace TetraStereo.Clar.Patch50.Rigidity
open Finset Quantum Inertia Six.Selection
open scoped Classical ComplexConjugate
noncomputable section

variable {x y : ℂ}

def direction (L : Reading) : ℂ := ⟨-imagSlope L,realSlope L⟩

theorem perpendicular (L : Reading) (r : ℝ) (p : 0 < r) :
    ∃ z : ℂ, Complex.normSq z = r ∧ z.re * realSlope L + z.im * imagSlope L = 0 := by
  by_cases e : direction L = 0
  · have a : realSlope L = 0 := congrArg Complex.im e
    exact ⟨Real.sqrt r,by rw [Complex.normSq_ofReal,Real.mul_self_sqrt p.le],by simp [a]⟩
  have u := Complex.normSq_pos.mpr e
  let c := Real.sqrt (r/Complex.normSq (direction L))
  refine ⟨(c : ℂ) * direction L,?_,?_⟩
  · rw [map_mul,Complex.normSq_ofReal,show c * c = r/Complex.normSq (direction L) from
      Real.mul_self_sqrt (div_pos p u).le,div_mul_cancel₀ _ u.ne']
  simp only [direction,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero,sub_zero]
  ring

theorem blind (a : x ≠ 0) (b : y ≠ 0) (L : Reading) :
    ∃ v, Complex.normSq v = Complex.normSq y ∧
      L (gram (vector (state x v))) = L (gram (vector (state x (-v)))) := by
  obtain ⟨z,e,h⟩ := perpendicular L _
    (mul_pos (Complex.normSq_pos.mpr a) (Complex.normSq_pos.mpr b))
  obtain ⟨v,hv,eq⟩ := boundary_point e
  refine ⟨v,hv,?_⟩
  rw [state_gram,state_gram,Complex.normSq_neg,mul_neg,eq,response_iff,
    Complex.neg_re,Complex.neg_im,neg_mul,neg_mul,←neg_add,h,neg_zero]

theorem scalar_collision {f : State → ℂ} (n : Exceptional f) (L : Reading) :
    ∃ D ∈ rays f, ∃ E ∈ rays f, D ≠ E ∧ L D = L E := by
  obtain ⟨x,y,a,b,rfl⟩ := n
  obtain ⟨v,p,k⟩ := blind a b L
  have h : v ≠ 0 := Complex.normSq_pos.mp (p.symm ▸ Complex.normSq_pos.mpr b)
  have m (t) (q : Complex.normSq t = Complex.normSq y) :
      gram (vector (state x t)) ∈ rays (state x y) := by
    have g := (pure_fiber (x := x) (y := y) (g := state x t)).mpr ⟨x,t,rfl,rfl,q⟩
    exact ⟨_,g.1,g.2,rfl⟩
  exact ⟨_,m v p,_,m (-v) (by rwa [Complex.normSq_neg]),(antipodes a h).2,k⟩

assert_kernel_only blind
assert_kernel_only scalar_collision
end
end TetraStereo.Clar.Patch50.Rigidity
