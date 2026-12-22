import TetraStereo.Combinatorics.FourLawRUCancelOrbit

namespace TetraStereo.Four.Law.Spectral.Binary
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {s t : AddChar G ℂ} {m a : ℕ}


theorem double_wave (hx : Rational x) (eq : Deck 3 x y) {i l : I}
    (ns : coeff x s i ≠ 0) (n2 : coeff x (2 • s) l ≠ 0) :
    Wave x y 1 (2 • s) (ratio x y s i ^ 2) := by
  apply promote hx eq n2
  rw [two_nsmul,sq]
  exact (Wave.base i ns).mul (Wave.base i ns)

theorem survive_mul (hx : Rational x) (hm : 0 < m) (kill : m • s = 0)
    {d : ℕ} {i : I} (nz : coeff x (d • s) i ≠ 0) {u : ℕ} (hu : u.Coprime m) :
    coeff x (d • u • s) i ≠ 0 := by
  rw [smul_comm]
  exact survives hx hm (by rw [smul_comm,kill,nsmul_zero]) nz hu

theorem three_torsion (hx : Rational x) (eq : Deck 3 x y) {i l k : I}
    (ns : coeff x s i ≠ 0) (n2 : coeff x (2 • s) l ≠ 0) (n3 : coeff x (3 • s) k ≠ 0)
    (hm : 0 < m) (kill : m • s = 0) :
    ∃ d : ℕ, 0 < d ∧ ratio x y s i ^ d = 1 := by
  obtain ⟨a,b,t,ha,hb,ht,et,eb⟩ := triple_units m hm.ne'
  refine orbit_torsion hx eq ns hm kill (by decide : 2 < 6) ha hb (fun u hu => ?_)
  have ku : m • u • s = 0 := by rw [smul_comm,kill,nsmul_zero]
  have ns' := survives hx hm kill ns hu
  have n2' := survive_mul hx hm kill n2 hu
  have n3' := survive_mul hx hm kill n3 hu
  have w3 : Wave x y 1 (3 • u • s) (ratio x y (u • s) i ^ 3) := by
    apply promote hx eq n3'
    rw [show 3 = 2+1 from rfl,succ_nsmul,pow_succ]
    exact (double_wave hx eq ns' n2').mul (Wave.base i ns')
  have v := double_wave hx eq (survives hx hm ku ns' ht) (survive_mul hx hm ku n2' ht)
  have A := (Wave.base (y := y) i (survives hx hm ku ns' ha)).mul v
  have B := w3.mul v
  have d := addOrderOf_dvd_iff_nsmul_eq_zero.mpr ku
  rw [← mul_smul 2 t,← add_smul,nsmul_eq_nsmul_iff_modEq.mpr (et.of_dvd d)] at A
  rw [← mul_smul 2 t,← add_smul,nsmul_eq_nsmul_iff_modEq.mpr (eb.of_dvd d)] at B
  have nb := survives hx hm ku ns' hb
  have f := w3.compare A (Wave.base k (hx.neg _ _ n3')) eq (by decide) (by decide)
  have g := (Wave.base i nb).compare B (Wave.base i (hx.neg _ _ nb)) eq (by decide) (by decide)
  rw [g,show ratio x y (u • s) i ^ 6 = (ratio x y (u • s) i ^ 3)^2 by ring,f]
  ring

theorem four_torsion (hx : Rational x) (eq : Deck 3 x y) {i l k : I}
    (ns : coeff x s i ≠ 0) (n2 : coeff x (2 • s) l ≠ 0) (n4 : coeff x (4 • s) k ≠ 0)
    (hm : 0 < m) (kill : m • s = 0) :
    ∃ d : ℕ, 0 < d ∧ ratio x y s i ^ d = 1 := by
  obtain ⟨a,b,ha,hb,e⟩ := two_units m 2 hm.ne'
  refine orbit_torsion hx eq ns hm kill (by decide : 2 < 4) ha hb (fun u hu => ?_)
  have ku : m • u • s = 0 := by rw [smul_comm,kill,nsmul_zero]
  have ns' := survives hx hm kill ns hu
  have n4' := survive_mul hx hm kill n4 hu
  have v := double_wave hx eq ns' (survive_mul hx hm kill n2 hu)
  have W := v.mul v
  rw [← add_smul,← pow_add] at W
  have U := (Wave.base (y := y) i (survives hx hm ku ns' ha)).mul
    (Wave.base i (survives hx hm ku ns' hb))
  rw [← add_smul,nsmul_eq_nsmul_iff_modEq.mpr
    (e.of_dvd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ku))] at U
  exact W.compare U (Wave.base k (hx.neg _ _ n4')) eq (by decide) (by decide)

assert_kernel_only three_torsion
assert_kernel_only four_torsion
end
end TetraStereo.Four.Law.Spectral.Binary
