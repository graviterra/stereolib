import TetraStereo.Combinatorics.UniversalMolClarSixEightPoints

/-! # Exact positive definite restrictions for all five quadruples
-/
namespace TetraStereo.Clar.Six.Eight
open Finset Curve Frame
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {a b c d e f : ℝ}

theorem quad0123 (p : Plane 3 a b c d e f)
    (h0 : a - 2*b + 3*c + d - 2*e + f = 0)
    (h1 : a - 2*c + 2*d + 4*f = 0)
    (h2 : a - 2*b + c + 3*d - 6*e + 9*f = 0)
    (h3 : a - 3*c + 3*d + 9*f = 0) : False := by
  have pa : a = 6*f := by linarith only [h0,h1,h2,h3]
  have pb : b = 2*d + 23*f/2 := by linarith only [h0,h1,h2,h3]
  have pc : c = d + 5*f := by linarith only [h0,h1,h2,h3]
  have pe : e = -f/2 := by linarith only [h0,h1,h2,h3]
  have q := p.plucker
  rw [pa,pb,pc,pe] at q
  obtain ⟨u,t⟩ := definite (x := d) (y := f) 1 6 (47/4)
    (by norm_num) (by norm_num) (by linear_combination q)
  apply p.live
  norm_num [pa,pb,pc,pe,u,t]

theorem quad0124 (p : Plane 3 a b c d e f)
    (h0 : a - 2*b + 3*c + d - 2*e + f = 0)
    (h1 : a - 2*c + 2*d + 4*f = 0)
    (h2 : a - 2*b + c + 3*d - 6*e + 9*f = 0)
    (h4 : a + 2*b + 4*d + 8*e + 16*f = 0) : False := by
  have pa : a = -4*e + 4*f := by linarith only [h0,h1,h2,h4]
  have pb : b = -4*e - 3*f/4 := by linarith only [h0,h1,h2,h4]
  have pc : c = -e - 5*f/8 := by linarith only [h0,h1,h2,h4]
  have pd : d = e - 37*f/8 := by linarith only [h0,h1,h2,h4]
  have q := p.plucker
  rw [pa,pb,pc,pd] at q
  obtain ⟨u,t⟩ := definite (x := e) (y := f) 3 (3/4) (441/64)
    (by norm_num) (by norm_num) (by linear_combination q)
  apply p.live
  norm_num [pa,pb,pc,pd,u,t]

theorem quad0134 (p : Plane 3 a b c d e f)
    (h0 : a - 2*b + 3*c + d - 2*e + f = 0)
    (h1 : a - 2*c + 2*d + 4*f = 0)
    (h3 : a - 3*c + 3*d + 9*f = 0)
    (h4 : a + 2*b + 4*d + 8*e + 16*f = 0) : False := by
  have pa : a = 6*f := by linarith only [h0,h1,h3,h4]
  have pb : b = -5*e/2 := by linarith only [h0,h1,h3,h4]
  have pc : c = -3*e/4 - f/2 := by linarith only [h0,h1,h3,h4]
  have pd : d = -3*e/4 - 11*f/2 := by linarith only [h0,h1,h3,h4]
  have q := p.plucker
  rw [pa,pb,pc,pd] at q
  obtain ⟨u,t⟩ := definite (x := e) (y := f) (49/16) (9/2) (35/4)
    (by norm_num) (by norm_num) (by linear_combination q)
  apply p.live
  norm_num [pa,pb,pc,pd,u,t]

theorem quad0234 (p : Plane 3 a b c d e f)
    (h0 : a - 2*b + 3*c + d - 2*e + f = 0)
    (h2 : a - 2*b + c + 3*d - 6*e + 9*f = 0)
    (h3 : a - 3*c + 3*d + 9*f = 0)
    (h4 : a + 2*b + 4*d + 8*e + 16*f = 0) : False := by
  have pa : a = -6*e + 3*f := by linarith only [h0,h2,h3,h4]
  have pb : b = -4*e - 3*f/4 := by linarith only [h0,h2,h3,h4]
  have pc : c = -e/2 - 3*f/8 := by linarith only [h0,h2,h3,h4]
  have pd : d = 3*e/2 - 35*f/8 := by linarith only [h0,h2,h3,h4]
  have q := p.plucker
  rw [pa,pb,pc,pd] at q
  obtain ⟨u,t⟩ := definite (x := e) (y := f) (13/4) (-29/8) (297/64)
    (by norm_num) (by norm_num) (by linear_combination q)
  apply p.live
  norm_num [pa,pb,pc,pd,u,t]

theorem quad1234 (p : Plane 3 a b c d e f)
    (h1 : a - 2*c + 2*d + 4*f = 0)
    (h2 : a - 2*b + c + 3*d - 6*e + 9*f = 0)
    (h3 : a - 3*c + 3*d + 9*f = 0)
    (h4 : a + 2*b + 4*d + 8*e + 16*f = 0) : False := by
  have pa : a = 6*f := by linarith only [h1,h2,h3,h4]
  have pb : b = -7*e/2 - f/2 := by linarith only [h1,h2,h3,h4]
  have pc : c = -e/4 - f/4 := by linarith only [h1,h2,h3,h4]
  have pd : d = -e/4 - 21*f/4 := by linarith only [h1,h2,h3,h4]
  have q := p.plucker
  rw [pa,pb,pc,pd] at q
  obtain ⟨u,t⟩ := definite (x := e) (y := f) (57/16) (15/8) (117/16)
    (by norm_num) (by norm_num) (by linear_combination q)
  apply p.live
  norm_num [pa,pb,pc,pd,u,t]

assert_kernel_only quad0123
assert_kernel_only quad0124
assert_kernel_only quad0134
assert_kernel_only quad0234
assert_kernel_only quad1234
end
end TetraStereo.Clar.Six.Eight
