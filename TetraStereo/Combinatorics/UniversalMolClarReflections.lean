import TetraStereo.Combinatorics.UniversalMolClarAngles

/-! # Gluing all pair comparisons into one orthogonal motion

Working relative to a single nonzero root, one nonreal coordinate
fixes the reflection choice on all other nonreal coordinates.
-/
namespace TetraStereo.Clar.Comparison
open Finset Complex
open scoped Classical ComplexConjugate
noncomputable section
variable {D : Type*} {a b : D → ℂ} {T : Finset (D × D)} {r : D}

def Aligned (a b : D → ℂ) := ∃ u : ℂ, Complex.normSq u = 1 ∧
  (b = u • a ∨ b = u • (fun i => conj (a i)))

theorem gluing (h : ∀ i, b i = a i ∨ b i = conj (a i))
    (s : ∀ i j, Complex.normSq (a i + a j) = Complex.normSq (b i + b j)) :
    b = a ∨ b = fun i => conj (a i) := by
  by_cases e : ∀ i, b i = a i
  · exact .inl (funext e)
  push Not at e
  obtain ⟨i,hi⟩ := e
  have f := (h i).resolve_left hi
  have ni : (a i).im ≠ 0 := by
    intro z
    exact hi (f.trans (Complex.ext rfl (by simp [z])))
  right
  funext j
  rcases h j with g|g
  · have k := s i j
    rw [f,g,normSq_add,normSq_add,normSq_conj] at k
    simp only [mul_re,conj_re,conj_im] at k
    have z := (mul_eq_zero.mp (show (a i).im * (a j).im = 0 by linarith)).resolve_left ni
    exact g.trans (Complex.ext rfl (by simp [z]))
  exact g

theorem align (ha : a r ≠ 0) (same : ∀ i, Complex.normSq (a i) = Complex.normSq (b i))
    (all : ∀ i j, Complex.normSq (a i + a j) = Complex.normSq (b i + b j)) :
    Aligned a b := by
  have hb : b r ≠ 0 := mt normSq_eq_zero.mpr (by rw [← same];exact (normSq_pos.mpr ha).ne')
  have ne := (map_ne_zero (starRingEnd ℂ)).mpr hb
  have rel := gluing (a := fun i => a i * conj (a r)) (b := fun i => b i * conj (b r))
    (fun i => edge_choice (same i) (same r) (all i r))
    (fun i j => by rw [← add_mul,← add_mul,normSq_mul,normSq_mul,all i j,
      normSq_conj,normSq_conj,same])
  rcases rel with e|e
  · refine ⟨conj (a r) / conj (b r),by simp [same,(normSq_pos.mpr hb).ne'],.inl ?_⟩
    funext i
    change b i = _ * a i
    rw [div_mul_eq_mul_div,eq_div_iff ne,mul_comm _ (a i)]
    exact congrFun e i
  · refine ⟨a r / conj (b r),by simp [same,(normSq_pos.mpr hb).ne'],.inr ?_⟩
    funext i
    change b i = _ * conj (a i)
    rw [div_mul_eq_mul_div,eq_div_iff ne,mul_comm _ (conj (a i))]
    simpa using congrFun e i

theorem root_unit (h : Data T a b) (ha : a r ≠ 0) :
    ∃ u : ℂ, Complex.normSq u = 1 ∧ u • b ∈ choices T r a := by
  have hb := (normSq_pos.mpr ha).ne'
  rw [h.1] at hb
  have one : Complex.normSq (a r / b r) = 1 := by rw [normSq_div,h.1,div_self hb]
  refine ⟨_,one,⟨fun i => ?_,fun e he => ?_⟩,?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,normSq_mul,one,one_mul,h.1]
  · simp only [Pi.smul_apply,smul_eq_mul,← mul_add,normSq_mul,one,one_mul,h.2 e he]
  · exact div_mul_cancel₀ _ (mt normSq_eq_zero.mpr hb)

assert_kernel_only align
assert_kernel_only root_unit
end
end TetraStereo.Clar.Comparison
