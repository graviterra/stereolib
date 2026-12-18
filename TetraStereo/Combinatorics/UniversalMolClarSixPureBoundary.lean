import TetraStereo.Combinatorics.UniversalMolClarSixPureDisk

/-! # Boundary and antipodes of the disk -/
namespace TetraStereo.Clar.Patch50.Rigidity
open Finset Quantum Inertia Support
open scoped Classical ComplexConjugate
noncomputable section

variable {x y z : ℂ} {D : Obs State}

theorem boundary_point (e : Complex.normSq z = Complex.normSq x * Complex.normSq y) :
    ∃ v, Complex.normSq v = Complex.normSq y ∧ conj x * v = z := by
  by_cases n : x = 0
  · rw [n,map_zero,zero_mul] at e
    exact ⟨y,rfl,by rw [n,map_zero,zero_mul,Complex.normSq_eq_zero.mp e]⟩
  have k : 0 < Complex.normSq x := Complex.normSq_pos.mpr n
  refine ⟨z / conj x,?_,mul_div_cancel₀ _ (by simp [n])⟩
  rw [map_div₀,Complex.normSq_conj,div_eq_iff k.ne',mul_comm]
  exact e

theorem boundary_iff : D ∈ boundary x y ↔ ∃ g : State → ℂ, TotalSinglet (vector g) ∧
    SameZ (vector (state x y)) (vector g) ∧ D = gram (vector g) := by
  constructor
  · rintro ⟨t,h,rfl⟩
    obtain ⟨v,k,e⟩ := boundary_point h
    have q := (pure_fiber (x := x) (y := y) (g := state x v)).mpr ⟨x,v,rfl,rfl,k⟩
    exact ⟨state x v,q.1,q.2,by rw [state_gram,k,e]⟩
  rintro ⟨g,m,n,rfl⟩
  obtain ⟨u,v,rfl,a,b⟩ := pure_fiber.mp ⟨m,n⟩
  exact ⟨conj u * v,by rw [map_mul,Complex.normSq_conj,a,b],by rw [state_gram,a,b]⟩

theorem unique_coordinate : Function.Injective
    (fun t : {z : ℂ // Complex.normSq z ≤ Complex.normSq x * Complex.normSq y} =>
      block (Complex.normSq x) (Complex.normSq y) t.val) := by
  intro s t e
  exact Subtype.ext (block_inj _ _ e)

theorem same_energy {H : Type*} [Fintype H] {r s : ℕ} {A : Ens H r} {B : Ens H s}
    (z : SameZ A B) : energy A = energy B := by
  unfold energy
  apply sum_congr rfl
  intro t _
  exact Complex.ofReal_inj.mp ((row_mass A t).symm.trans ((z t).trans (row_mass B t)))

theorem antipodes (a : x ≠ 0) (b : y ≠ 0) :
    SameZ (vector (state x y)) (vector (state x (-y))) ∧
    gram (vector (state x y)) ≠ gram (vector (state x (-y))) := by
  have t := (pure_fiber (x := x) (y := y) (g := state x (-y))).mpr
    ⟨x,-y,rfl,rfl,by simp⟩
  refine ⟨t.2,fun e => ?_⟩
  rw [state_gram,state_gram,Complex.normSq_neg,mul_neg] at e
  have n := block_inj _ _ e
  apply mul_ne_zero (show conj x ≠ 0 by simp [a]) b
  linear_combination n / 2

assert_kernel_only boundary_iff
assert_kernel_only unique_coordinate
assert_kernel_only antipodes
end
end TetraStereo.Clar.Patch50.Rigidity
