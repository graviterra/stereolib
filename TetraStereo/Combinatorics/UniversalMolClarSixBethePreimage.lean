import TetraStereo.Combinatorics.UniversalMolClarSixBetheCode

/-! # Real coefficient preimages and conjugate superpositions
-/
namespace TetraStereo.Clar.Six.Bethe
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Menu Polynomial Complex
variable {P Q : ℂ[X]} {J H : Type*} [Fintype H]
  {R : H → Dial} {F : (J → ℂ) →ₗ[ℂ] Vector H} {n : ℕ}

theorem Fits.real [Fintype J] (w : Fits R F n) (b : RealBasis F)
    (h : Reflect P) (p : P.natDegree < n) :
    ∃ x : RVec J, ∀ z, scan R F (up x) z = P.eval z := by
  obtain ⟨x,v⟩ := w.preimage p
  have u : (fun i => conj (x i)) = x := by
    apply visit_inj (A := scan R F) w.reads.injective w.low (ticks_inj n)
    funext j
    change scan R F (fun i => conj (x i)) (ticks n j) = scan R F x (ticks n j)
    rw [ticks,←Complex.ofReal_natCast,←scan_star b,v,h,Complex.conj_ofReal]
  have e : up (fun i => (x i).re) = x :=
    funext fun i => Complex.conj_eq_iff_re.mp (congrFun u i)
  exact ⟨_,by rw [e]; exact v⟩

theorem two_norms (A B : ℂ) :
    Complex.normSq (A+I*B) = Complex.normSq (A-I*B) ↔ A * conj B - conj A * B = 0 := by
  rw [←Complex.ofReal_inj,Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_conj_mul_self,←sub_eq_zero]
  have v : conj (A+I*B) * (A+I*B) - conj (A-I*B) * (A-I*B) =
      -(2*I) * (A * conj B - conj A * B) := by
    simp only [map_add,map_sub,map_mul,Complex.conj_I]
    ring
  rw [v,mul_eq_zero]
  simp

theorem equality (p : Reflect P) (q : Reflect Q) {x y : RVec J}
    (u : ∀ z, scan R F (up x) z = P.eval z) (v : ∀ z, scan R F (up y) z = Q.eval z)
    (t : ℝ) :
    probability R (shiftedPoint t) (F (wave x y)) =
      probability R (shiftedPoint t) (F (wave x (-y))) ↔ wronskian P Q (t : ℂ) = 0 := by
  have e : up (-y) = -up y := by funext i; simp [up]
  rw [shift_iff,←scan_at,←scan_at,wave_scan,wave_scan,e,map_neg,Pi.neg_apply,
    u,v,mul_neg,←sub_eq_add_neg,two_norms,p,q,wronskian,shiftedPoint,map_add,
    Complex.conj_ofReal,Complex.conj_I,←sub_eq_add_neg]

assert_kernel_only Fits.real
assert_kernel_only equality
end
end TetraStereo.Clar.Six.Bethe
