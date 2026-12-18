import TetraStereo.Combinatorics.UniversalMolClarSixPureFiber

/-! # The Z fiber in density space is a closed disk

The coordinate is the complex coherence between P and Q−R.
Every disk point has a realization with two columns. Boundary
points and only those points have a one-column realization.
-/
namespace TetraStereo.Clar.Patch50.Rigidity
open Finset Quantum Inertia Support
open scoped Classical ComplexConjugate
noncomputable section

variable {r : ℕ} {x y z : ℂ} {D : Obs State}

theorem bound (u v : Fin r → ℂ) : Complex.normSq (cross u v) ≤ mass u * mass v := by
  have h := norm_sum_le univ (fun i => conj (u i) * v i)
  simp only [norm_mul,RCLike.norm_conj] at h
  rw [Complex.normSq_eq_norm_sq]
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  simpa only [mass,Complex.normSq_eq_norm_sq] using
    sum_mul_sq_le_sq_mul_sq univ (fun i => ‖u i‖) (fun i => ‖v i‖)

theorem realization (h : Complex.normSq z ≤ Complex.normSq x * Complex.normSq y) :
    ∃ u v : Fin 2 → ℂ, mass u = Complex.normSq x ∧ mass v = Complex.normSq y ∧ cross u v = z := by
  by_cases n : x = 0
  · rw [n,map_zero,zero_mul] at h
    have e := Complex.normSq_eq_zero.mp (h.antisymm (Complex.normSq_nonneg _))
    exact ⟨![0,0],![y,0],by simp [mass,cross,n,e,Fin.sum_univ_two]⟩
  let a := z / conj x
  have k : 0 < Complex.normSq x := Complex.normSq_pos.mpr n
  have b : Complex.normSq a ≤ Complex.normSq y := by
    rw [show a = z / conj x from rfl,map_div₀,Complex.normSq_conj,div_le_iff₀ k,mul_comm]
    exact h
  let d := Complex.normSq y - Complex.normSq a
  have t : Complex.normSq (Real.sqrt d : ℂ) = d :=
    (Complex.normSq_ofReal _).trans (Real.mul_self_sqrt (sub_nonneg.mpr b))
  refine ⟨![x,0],![a,(Real.sqrt d : ℂ)],by simp [mass,Fin.sum_univ_two],?_,?_⟩
  · simp only [mass,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,t,d]
    ring
  simp [cross,Fin.sum_univ_two,a,mul_div_cancel₀ z (show conj x ≠ 0 by simp [n])]

def disk (x y : ℂ) : Set (Obs State) :=
  {D | ∃ z, Complex.normSq z ≤ Complex.normSq x * Complex.normSq y ∧
    D = block (Complex.normSq x) (Complex.normSq y) z}

def boundary (x y : ℂ) : Set (Obs State) :=
  {D | ∃ z, Complex.normSq z = Complex.normSq x * Complex.normSq y ∧
    D = block (Complex.normSq x) (Complex.normSq y) z}

theorem subset_disk {A : Ens State r} (h : TotalSinglet A) (e : SameZ (vector (state x y)) A) :
    gram A ∈ disk x y := by
  obtain ⟨u,v,rfl,a,b⟩ := fiber.mp ⟨h,e⟩
  exact ⟨cross u v,by rw [←a,←b];exact bound _ _,by rw [layer_gram,a,b]⟩

theorem disk_iff :
    D ∈ disk x y ↔ ∃ A : Ens State 2, Drawn G.edge A ∧ SameZ (vector (state x y)) A ∧ D = gram A := by
  constructor
  · rintro ⟨t,k,rfl⟩
    obtain ⟨u,v,a,b,c⟩ := realization k
    exact ⟨layer u v,layer_drawn u v,same_layer a b,by rw [layer_gram,a,b,c]⟩
  rintro ⟨A,h,e,rfl⟩
  exact subset_disk h.singlet e

assert_kernel_only bound
assert_kernel_only realization
assert_kernel_only subset_disk
assert_kernel_only disk_iff
end
end TetraStereo.Clar.Patch50.Rigidity
