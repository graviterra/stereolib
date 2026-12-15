import TetraStereo.Combinatorics.UniversalNoiseHexReconstructScalar

/-!
# A deterministic six-cycle realization from its three opposite distances

Half-diagonals anchor a triangular frame. If the midpoints differ then
all half-diagonals lie in the reference plane. If they coincide then
the final half-diagonal may have a nonzero height above it. This one
coordinate rule handles both branches and their shared degeneracy.
-/
namespace TetraStereo.Combinatorics.Universal.Noise.Hex
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

namespace Build

def U (g : Diag) : Fin 3 → V :=
  ![!₂[g.r/2,0,0],!₂[g.p/2,g.s/2,0],!₂[g.p/2,g.t/2,g.h/2]]

def M (A B : ℝ) : Fin 3 → V := ![0,!₂[0,0,A/2],!₂[0,0,B/2]]

private theorem norm_sq (p : V) : ‖p‖^2 = p 0^2 + p 1^2 + p 2^2 := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp [Fin.sum_univ_succ]
  ring

variable {q a b c A B : ℝ} {g : Diag}

theorem Fits.read (h : Fits q a b c g) : d (U g) = ![a,b,c] := by
  funext i
  fin_cases i <;> simp [d,U,norm_sq] <;> linarith only [h.first,h.second,h.third]

set_option maxHeartbeats 1200000 in
theorem Fits.frame (h : Fits q a b c g)
    (hA : A^2 = 2*(q+1)-a-b)
    (hB : B^2 = 2*(q+1)-c-a)
    (hAB : (A-B)^2 = 2*(q+1)-b-c)
    (zA : A*g.h = 0) (zB : B*g.h = 0) :
    Frame q (M A B) (U g) := by
  intro i j ne
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals simp [M,U,norm_sq]
  all_goals repeat' apply And.intro
  all_goals linarith only [h.first,h.second,h.third,h.first_dot,h.last_dot,hA,hB,hAB,zA,zB]

def base (q a b c : ℝ) : Fin 3 → V :=
  M (Real.sqrt (2*(q+1)-a-b))
    (offset (2*(q+1)-b-c) (2*(q+1)-c-a) (2*(q+1)-a-b))

theorem planar (pos : 0 < a) (minor : (q-1)^2 < a*b)
    (hy : 0 ≤ 2*(q+1)-c-a) (hz : 0 ≤ 2*(q+1)-a-b)
    (hg : a*b*c-(q-1)^2*(a+b+c)-2*(q-1)^3=0)
    (area : let x := 2*(q+1)-b-c
            let y := 2*(q+1)-c-a
            let z := 2*(q+1)-a-b
            2*(x*y+y*z+z*x) = x^2+y^2+z^2) :
    Frame q (base q a b c) (U (diag q a b c)) ∧ d (U (diag q a b c)) = ![a,b,c] := by
  obtain ⟨h,k⟩ := diagonal pos minor hg.ge
  obtain ⟨ha,hb,hab⟩ := midpoint (x := 2*(q+1)-b-c) hy hz area
  exact ⟨h.frame ha hb hab (by rw [k hg,mul_zero]) (by rw [k hg,mul_zero]),h.read⟩

theorem central (lo : 1 < q) (hi : q ≤ 3) :
    Frame q (base q (q+1) (q+1) (q+1)) (U (diag q (q+1) (q+1) (q+1))) ∧
    d (U (diag q (q+1) (q+1) (q+1))) = ![q+1,q+1,q+1] := by
  have ha : 0 < q+1 := by linarith only [lo]
  have minor : (q-1)^2 < (q+1)*(q+1) := by linarith only [lo]
  have hg : 0 ≤ (q+1)*(q+1)*(q+1)-(q-1)^2*((q+1)+(q+1)+(q+1))-2*(q-1)^3 := by
    linarith only [mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hi)]
  have h := (diagonal ha minor hg).1
  have z : 2*(q+1)-(q+1)-(q+1) = 0 := by ring
  refine ⟨?_,h.read⟩
  simp only [base,z,Real.sqrt_zero,offset,if_true]
  exact h.frame (by rw [z]; ring) (by rw [z]; ring) (by rw [z]; ring) (zero_mul _) (zero_mul _)

assert_kernel_only Fits.read
assert_kernel_only Fits.frame
assert_kernel_only planar
assert_kernel_only central
end Build
end
end TetraStereo.Combinatorics.Universal.Noise.Hex
