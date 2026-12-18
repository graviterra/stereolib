import TetraStereo.Combinatorics.UniversalMolClarSixBetheShift

/-! # A full system of coordinates on a fixed product curve
-/
namespace TetraStereo.Clar.Six.Bethe
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Menu Polynomial
variable {J H : Type*} [Fintype H]
  {R : H → Dial} {F : (J → ℂ) →ₗ[ℂ] Vector H} {n : ℕ}

def scan (R : H → Dial) (F : (J → ℂ) →ₗ[ℂ] Vector H) :=
  (Curve.restrict R).comp ((response H).comp F)

theorem scan_at (x : J → ℂ) (z : ℂ) : scan R F x z = response H (F x) (settings R z) := rfl

def up (x : RVec J) : J → ℂ := fun i => x i

theorem wave_scan (x y : RVec J) (z : ℂ) :
    scan R F (wave x y) z = scan R F (up x) z + Complex.I * scan R F (up y) z := by
  have h : wave x y = up x + Complex.I • up y := funext (wave_eq x y)
  rw [h,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem scan_star (b : RealBasis F) (x : J → ℂ) (u : ℝ) :
    conj (scan R F x u) = scan R F (fun i => conj (x i)) u := by
  let p : RVec J := fun i => (x i).re
  let q : RVec J := fun i => (x i).im
  have r : x = wave p q := rfl
  rw [r,show (fun i => conj (wave p q i)) = wave p (-q) from rfl,scan_at,scan_at,
    real_wave b,real_wave b,map_neg]
  simp only [response_at,map_sum,map_prod,map_mul,conj_wave,settings,Dial.real]

variable [Fintype J]

structure Fits (R : H → Dial) (F : (J → ℂ) →ₗ[ℂ] Vector H) (n : ℕ) : Prop where
  size : Fintype.card J = n
  cost_lt : cost univ.toList R < n
  reads : Reads R ((response H).comp F)

theorem fits (i : Function.Injective F) (q : Fintype.card J = n) (m : 0 < n) :
    ∃ R, Fits R F n := by
  obtain ⟨R,h,s,_⟩ := segre (F := (response H).comp F) univ.nodup_toList
    (by rw [Module.finrank_pi,q]; exact m)
    (fun x => response_multi (F x)) ((response_inj H).comp i)
  rw [Module.finrank_pi,q] at h
  exact ⟨R,q,h,s⟩

theorem Fits.low (w : Fits R F n) (x : J → ℂ) : Low (scan R F x) n :=
  Curve.low univ.nodup_toList (response_multi (F x)) w.cost_lt

theorem Fits.preimage (w : Fits R F n) {P : ℂ[X]} (p : P.natDegree < n) :
    ∃ x, ∀ z, scan R F x z = P.eval z := by
  obtain ⟨x,u⟩ := realize (A := scan R F) w.reads.injective w.low
    ((Module.finrank_pi ℂ).trans w.size) (f := fun z => P.eval z) ⟨P,p,fun _ => rfl⟩
  exact ⟨x,congrFun u⟩

assert_kernel_only scan_star
assert_kernel_only fits
assert_kernel_only Fits.preimage
end
end TetraStereo.Clar.Six.Bethe
