import TetraStereo.Combinatorics.UniversalMolIdealMichelMotion
import TetraStereo.Combinatorics.UniversalMolIdealMichelSigns

/-! # The whole triangle preserves every consecutive volume sign -/
namespace TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Michel
open HexagonStrip
noncomputable section
private abbrev Edges := Fin 16 → V

private def sum3 (r t p : ℝ) (x y z : V) : V := r • x + t • y + p • z

private theorem lin (r t p : ℝ) (x y z a b : V) :
    det (sum3 r t p x y z) a b = r*det x a b + t*det y a b + p*det z a b := by
  simp [sum3,det]
  ring

private theorem lin2 (r t p : ℝ) (x y z a b : V) :
    det a (sum3 r t p x y z) b = r*det a x b + t*det a y b + p*det a z b := by
  simp [sum3,det]
  ring

private theorem lin3 (r t p : ℝ) (x y z a b : V) :
    det a b (sum3 r t p x y z) = r*det a b x + t*det a b y + p*det a b z := by
  simp [sum3,det]
  ring

private def E (a : Fin 3) : Edges := fun i => lift (iedge (snapshot a) i)

private def F (i : Fin 16) (a b c : Edges) :=
  let f (x y z : Edges) := det (x i) (y (i+1)) (z (i+2))
  (hand i : ℝ) * (f a b c + f a c b + f b a c + f b c a + f c a b + f c b a)

private theorem rotateF (i : Fin 16) (a b c : Edges) : F i a b c = F i c a b := by
  unfold F
  dsimp only
  ring

private theorem coeff (i : Fin 16) (a b c : Fin 3) : 0 < F i (E a) (E b) (E c) := by
  have h : 0 < ((hand i * polar i a b c : ℤ) : ℝ) := by exact_mod_cast polar_cert i a b c
  rw [show F i (E a) (E b) (E c) = ((hand i * polar i a b c : ℤ) : ℝ)/1000000^3 by
    simp only [F,E,lift_det,polar,triple,Int.cast_add,Int.cast_mul]
    ring]
  exact div_pos h (by norm_num)

variable {r t p : ℝ}

private def G (r t p : ℝ) : Edges :=
  fun i => sum3 r t p (E 0 i) (E 1 i) (E 2 i)

private theorem positive (hr : 0 ≤ r) (ht : 0 ≤ t) (hp : 0 ≤ p)
    (sum : r+t+p=1) (i : Fin 16) (b c : Edges)
    (h : ∀ a, 0 < F i (E a) b c) : 0 < F i (G r t p) b c := by
  have law : F i (G r t p) b c =
      r*F i (E 0) b c + t*F i (E 1) b c + p*F i (E 2) b c := by
    simp only [F,G,lin,lin2,lin3]
    ring
  rw [law]
  have pos : 0 < r ∨ 0 < t ∨ 0 < p := by by_contra! l; linarith
  have l := mul_nonneg hr (h 0).le
  have m := mul_nonneg ht (h 1).le
  have n := mul_nonneg hp (h 2).le
  rcases pos with v|v|v
  · linarith only [mul_pos v (h 0),m,n]
  · linarith only [mul_pos v (h 1),l,n]
  · linarith only [mul_pos v (h 2),l,m]

theorem volume_triangle (hr : 0 ≤ r) (ht : 0 ≤ t) (hp : 0 ≤ p) (sum : r+t+p=1)
    (i : Fin 16) :
    let v := fun j => r • lift (iedge reactant j) + t • lift (iedge transition j) +
      p • lift (iedge product j)
    0 < (hand i : ℝ) * det (v i) (v (i+1)) (v (i+2)) := by
  have h : 0 < F i (G r t p) (G r t p) (G r t p) := by
    apply positive hr ht hp sum
    intro a
    rw [rotateF]
    apply positive hr ht hp sum
    intro b
    rw [rotateF]
    apply positive hr ht hp sum
    exact fun c => coeff i c b a
  change 0 < (hand i : ℝ) * det (G r t p i) (G r t p (i+1)) (G r t p (i+2))
  simp only [F] at h
  linarith only [h]

assert_kernel_only volume_triangle
end
end TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Michel
