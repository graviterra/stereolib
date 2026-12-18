import TetraStereo.Combinatorics.UniversalMolClarPin

/-! # Rigidity of a planar pair measured against one reference -/
namespace TetraStereo.Clar.Matching
open scoped ComplexConjugate
noncomputable section
variable {x y z X Y Z : ℂ}

theorem dot_choices (hx : Complex.normSq x = Complex.normSq X)
    (hz : Complex.normSq z = Complex.normSq Z) (h : dot x z = dot X Z) :
    X * conj Z = x * conj z ∨ X * conj Z = conj (x * conj z) := by
  apply Comparison.edge_choice hx hz
  apply Complex.ofReal_injective
  have f (a b : ℂ) : (Complex.normSq (a+b) : ℂ) =
      Complex.normSq a + Complex.normSq b + dot a b := by
    simp only [Complex.normSq_eq_conj_mul_self,map_add,dot]
    ring
  rw [f,f,hx,hz,h]

theorem scale_dot (x y z : ℂ) :
    (Complex.normSq z : ℂ) * dot x y = dot (x * conj z) (y * conj z) := by
  simp only [Complex.normSq_eq_conj_mul_self,dot,map_mul,starRingEnd_self_apply]
  ring

/-- With one nonzero reference, the unmeasured pairing has at most
two values. Their sum is determined by the measured pairings. -/
theorem dot_sum (hx : Complex.normSq x = Complex.normSq X)
    (hy : Complex.normSq y = Complex.normSq Y)
    (hz : Complex.normSq z = Complex.normSq Z)
    (p : dot x z = dot X Z) (q : dot y z = dot Y Z) (nz : z ≠ 0)
    (ne : dot x y ≠ dot X Y) :
    (Complex.normSq z : ℂ) * (dot x y + dot X Y) = dot x z * dot y z := by
  have alt : dot (x * conj z) (y * conj z) ≠ dot (X * conj Z) (Y * conj Z) := by
    rw [←scale_dot,←scale_dot,←hz]
    exact fun e => ne (mul_left_cancel₀ (by simp [nz]) e)
  rw [mul_add,scale_dot,hz,scale_dot]
  rcases dot_choices hx hz p with i|i <;> rcases dot_choices hy hz q with j|j <;>
    rw [i,j] at alt ⊢ <;> simp only [dot,map_mul,starRingEnd_self_apply] at alt ⊢
  · exact (alt rfl).elim
  · ring
  · ring
  exact (alt (by ring)).elim

theorem dot_rigid (hx : Complex.normSq x = Complex.normSq X)
    (hy : Complex.normSq y = Complex.normSq Y)
    (hz : Complex.normSq z = Complex.normSq Z)
    (p : dot x z = dot X Z) (q : dot y z = dot Y Z) (nz : z ≠ 0)
    (real : conj x = x) (refReal : conj z = z) :
    dot x y = dot X Y := by
  have i : X * conj Z = x * conj z := by
    rcases dot_choices hx hz p with i|i
    · exact i
    rw [i,map_mul,real,refReal,refReal]
  apply mul_left_cancel₀ (show (Complex.normSq z : ℂ) ≠ 0 by simp [nz])
  rw [scale_dot,hz,scale_dot,i]
  rcases dot_choices hy hz q with j|j
  · rw [j]
  rw [j]
  simp only [dot,map_mul,starRingEnd_self_apply,real,refReal]
  ring

assert_kernel_only dot_sum
assert_kernel_only dot_rigid
end
end TetraStereo.Clar.Matching
