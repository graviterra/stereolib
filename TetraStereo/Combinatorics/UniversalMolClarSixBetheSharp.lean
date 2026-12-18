import TetraStereo.Combinatorics.UniversalMolClarSixBetheDistance

/-! # A sharp threshold on one fixed product curve for every real code
-/
namespace TetraStereo.Clar.Six.Bethe
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Menu Quantum Inertia
variable {J H : Type*} [Fintype J] [Fintype H]
  {R : H → Dial} {F : (J → ℂ) →ₗ[ℂ] Vector H} {a k : ℕ}
  {S : Finset ℝ} {x y : J → ℂ}

theorem Fits.sufficient (w : Fits R F (a+2)) (h : RealProducts (F x) (F y))
    (u : 2*a+1 ≤ S.card)
    (e : ∀ z ∈ S, probability R (shiftedPoint z) (F x) = probability R (shiftedPoint z) (F y)) :
    gram (vector (F x)) = gram (vector (F y)) := by
  obtain ⟨t,i,v⟩ := extract u
  exact w.separates h i fun j => e _ (v j)

theorem Fits.insufficient (w : Fits R F (a+2)) (b : RealBasis F) (u : S.card ≤ 2*a) :
    ∃ x y, Rivals (F x) (F y) ∧ ∀ z ∈ S,
      probability R (shiftedPoint z) (F x) = probability R (shiftedPoint z) (F y) := by
  obtain ⟨t,h⟩ := pad u
  obtain ⟨x,y,r,g⟩ := w.rivals b t
  exact ⟨x,y,r,fun z e => (g z).mpr (h z e)⟩

theorem Fits.sharp (w : Fits R F (a+2)) (b : RealBasis F) (t : Fin k → ℝ) :
    RecoversWith F (fun j => line R (t j)) ↔ 2*a+1 ≤ (univ.image t).card := by
  constructor
  · intro h
    by_contra! n
    obtain ⟨x,y,r,e⟩ := w.insufficient b (S := univ.image t) (by omega)
    refine r.different (h x y r.left r.right (real_agree r) fun j => ?_)
    rw [line_score,line_score]
    exact e _ (mem_image_of_mem _ (mem_univ j))
  intro u x y _ _ h e
  apply w.sufficient h u
  intro z d
  obtain ⟨j,_,rfl⟩ := mem_image.mp d
  simpa only [line_score] using e j

theorem exact_line (b : RealBasis F) (i : Function.Injective F)
    (q : Fintype.card J = a+2) :
    ∃ R : H → Dial, Fits R F (a+2) ∧
      (∀ k (t : Fin k → ℝ), RecoversWith F (fun j => line R (t j)) ↔
        2*a+1 ≤ (univ.image t).card) ∧
      (∀ S, IsLeast (Distances F R S) (S.card - 2*a)) := by
  obtain ⟨R,w⟩ := fits i q (by omega)
  exact ⟨R,w,fun _ => w.sharp b,w.minimum_distance b⟩

assert_kernel_only Fits.sharp
assert_kernel_only exact_line
end
end TetraStereo.Clar.Six.Bethe
