import TetraStereo.Combinatorics.UniversalMolClarSixBethePlane

/-! # A prescribed coincidence set on the shifted product line
-/
namespace TetraStereo.Clar.Six.Bethe
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Menu Quantum Inertia
variable {J H : Type*} [Fintype H]
  {R : H → Dial} {F : (J → ℂ) →ₗ[ℂ] Vector H} {a : ℕ}

def line (R : H → Dial) (z : ℝ) := product_readout (initial R (shiftedPoint z))

theorem line_score (R : H → Dial) (z : ℝ) (f : Vector H) :
    line R z (gram (vector f)) = probability R (shiftedPoint z) f :=
  product_score _ _

theorem line_iff (b : RealBasis F) (x y : RVec J) (z : ℝ) :
    line R z (Menu.skew (underlying F x) (underlying F y)) = 0 ↔
      probability R (shiftedPoint z) (F (wave x y)) =
        probability R (shiftedPoint z) (F (wave x (-y))) := by
  rw [←skew_gram,map_sub,line_score,line_score,sub_eq_zero,real_wave b,real_wave b,map_neg]

theorem full_zeros {m : ℕ} (t : Fin m → ℝ) (z : ℝ) :
    (full t).eval (z : ℂ) = 0 ↔ z ∈ Set.range t := by
  rw [full,nodes_eval,prod_eq_zero_iff]
  simp [Set.mem_range,sub_eq_zero,eq_comm]

variable [Fintype J]

theorem Fits.contacts (w : Fits R F (a+2)) (b : RealBasis F) (t : Fin (2*a) → ℝ) :
    ∃ x y : RVec J, ∀ z : ℝ,
      line R z (Menu.skew (underlying F x) (underlying F y)) = 0 ↔ z ∈ Set.range t := by
  obtain ⟨P,Q,p,q,m,n,h⟩ := inverse_wronski t
  obtain ⟨x,v⟩ := w.real b p (by omega)
  obtain ⟨y,u⟩ := w.real b q (by omega)
  refine ⟨x,y,fun z => ?_⟩
  rw [line_iff b,equality p q v u,h,mul_eq_zero,full_zeros]
  simp

theorem Fits.rivals (w : Fits R F (a+2)) (b : RealBasis F) (t : Fin (2*a) → ℝ) :
    ∃ x y, Rivals (F x) (F y) ∧ ∀ z : ℝ,
      probability R (shiftedPoint z) (F x) = probability R (shiftedPoint z) (F y)
        ↔ z ∈ Set.range t := by
  obtain ⟨u,v,e⟩ := w.contacts b t
  obtain ⟨z,q⟩ := (Set.finite_range t).exists_notMem
  have r : Menu.skew (underlying F u) (underlying F v) ≠ 0 :=
    fun h => q ((e z).mp (by rw [h,map_zero]))
  obtain ⟨x,y,c,k,h,m⟩ := orthogonalize r
  refine ⟨wave x y,wave x (-y),by rw [real_wave b,real_wave b,map_neg]; exact h,fun z => ?_⟩
  rw [←line_iff b,m,map_smul,smul_eq_mul,mul_eq_zero,e]
  exact or_iff_right k

assert_kernel_only Fits.contacts
assert_kernel_only Fits.rivals
end
end TetraStereo.Clar.Six.Bethe
