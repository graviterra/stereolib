import TetraStereo.Combinatorics.UniversalModeProjectionAvoid
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # One determinant detects injectivity on an arbitrary triple span

Write W for the coefficient map and G for any inner inverse with WGW=W.
Given projection L, test I−GW+LW. It is the identity at L=G. If it is
injective then LWv=0 implies GWv=0 by applying the test to GWv. Hence
Wv=0. This argument does not require a rank assumption or case split.
-/
namespace TetraStereo.Combinatorics.Universal.Mode
open HexagonStrip
noncomputable section

variable {M : Type} [Fintype M]

theorem from_columns (G : (M → ℝ) →ₗ[ℝ] V) :
    ∃ u : M → V, ∀ x : M → ℝ, project u x = G x := by
  classical
  refine ⟨fun i => G (Pi.single i 1),fun x => ?_⟩
  have basis : ∑ i, x i • (Pi.single i 1 : M → ℝ) = x := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  simpa only [map_sum,map_smul,project] using congrArg G basis

def cols (x y z : M → ℝ) : V →ₗ[ℝ] (M → ℝ) where
  toFun v := v 0 • x + v 1 • y + v 2 • z
  map_add' a b := by simp only [PiLp.add_apply,add_smul]; abel
  map_smul' a b := by simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,
    smul_add,mul_smul]

omit [Fintype M] in
theorem cols_apply (x y z : M → ℝ) (v : V) :
    cols x y z v = v 0 • x + v 1 • y + v 2 • z := rfl

omit [Fintype M] in
theorem inner_inverse (W : V →ₗ[ℝ] (M → ℝ)) :
    ∃ G : (M → ℝ) →ₗ[ℝ] V, ∀ v, W (G (W v)) = W v := by
  obtain ⟨g,hg⟩ := W.rangeRestrict.exists_rightInverse_of_surjective W.range_rangeRestrict
  obtain ⟨G,hG⟩ := g.exists_extend
  refine ⟨G,fun v => ?_⟩
  have eq : G (W v) = g (W.rangeRestrict v) := LinearMap.congr_fun hG (W.rangeRestrict v)
  rw [eq]
  exact congrArg Subtype.val (LinearMap.congr_fun hg (W.rangeRestrict v))

private theorem det_trivial {A B C v : V} (nz : det A B C ≠ 0)
    (e : v 0 • A + v 1 • B + v 2 • C = 0) : v = 0 := by
  have a : v 0 * det A B C = 0 := by
    calc
      _ = det (v 0 • A + v 1 • B + v 2 • C) B C := by
        simp only [det,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]; ring
      _ = 0 := by rw [e]; simp [det]
  have b : v 1 * det A B C = 0 := by
    calc
      _ = det A (v 0 • A + v 1 • B + v 2 • C) C := by
        simp only [det,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]; ring
      _ = 0 := by rw [e]; simp [det]
  have c : v 2 * det A B C = 0 := by
    calc
      _ = det A B (v 0 • A + v 1 • B + v 2 • C) := by
        simp only [det,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]; ring
      _ = 0 := by rw [e]; simp [det]
  ext i
  fin_cases i
  · exact (mul_eq_zero.mp a).resolve_right nz
  · exact (mul_eq_zero.mp b).resolve_right nz
  exact (mul_eq_zero.mp c).resolve_right nz

def east : V := !₂[1,0,0]
def north : V := !₂[0,1,0]
def up : V := !₂[0,0,1]

private theorem sum_unit (v : V) : v 0 • east + v 1 • north + v 2 • up = v := by
  ext i
  fin_cases i <;> simp [east,north,up]

def test (x y z : M → ℝ) (G : (M → ℝ) →ₗ[ℝ] V) (u : M → V) :=
  probe x y z (east-G x) (north-G y) (up-G z) u

theorem test_nonzero (x y z : M → ℝ) (G : (M → ℝ) →ₗ[ℝ] V) :
    ∃ u, test x y z G u ≠ 0 := by
  obtain ⟨u,h⟩ := from_columns G
  exact ⟨u,by simp [test,probe,h,det,east,north,up]⟩

theorem test_injective (x y z : M → ℝ) (G : (M → ℝ) →ₗ[ℝ] V) (u : M → V)
    (ok : ∀ v, cols x y z (G (cols x y z v)) = cols x y z v)
    (nz : test x y z G u ≠ 0) (v : V) (zero : project u (cols x y z v) = 0) :
    cols x y z v = 0 := by
  let w := G (cols x y z v)
  have h : cols x y z w = cols x y z v := ok v
  have rel : w 0 • (east-G x + project u x) + w 1 • (north-G y + project u y)
      + w 2 • (up-G z + project u z) =
      w - G (cols x y z w) + project u (cols x y z w) := by
    conv_rhs => lhs; lhs; rw [← sum_unit w]
    simp only [cols_apply,map_add,map_smul,project_add,project_smul,smul_add,smul_sub]
    abel
  rw [h,zero,show G (cols x y z v) = w by rfl,sub_self,add_zero] at rel
  have hw := det_trivial (v:=w) (A:=east-G x+project u x) (B:=north-G y+project u y)
    (C:=up-G z+project u z) nz rel
  rw [← h,hw,map_zero]

assert_kernel_only from_columns
assert_kernel_only cols_apply
assert_kernel_only inner_inverse
assert_kernel_only test_nonzero
assert_kernel_only test_injective
end
end TetraStereo.Combinatorics.Universal.Mode
