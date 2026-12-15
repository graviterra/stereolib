import TetraStereo.Combinatorics.UniversalAtlasSegmentMeter

/-! # Closed-segment tests from a squared distance table in any dimension

Three Gram rows capture the residual of an intersection equation exactly,
including parallel and zero-length segments. The pre-existing rational test
therefore applies directly to a table realized in a high-dimensional space.
The transfer argument can use this test before selecting spatial directions.
-/
namespace TetraStereo.Combinatorics.Universal.Mode
open HexagonStrip
noncomputable section

open HexagonCage UniversalStereo
open scoped InnerProductSpace
variable {I : Type} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Gram

def row (u v w x : E) : V :=
  WithLp.toLp 2 fun i => ⟪![u,v,w] i,x⟫_ℝ

theorem zero_iff (u v w : E) (s t : ℝ) :
    s • row u v w u = row u v w w + t • row u v w v ↔ s • u = w + t • v := by
  constructor
  · intro eq
    let z := s • u - (w + t • v)
    have orth (i : Fin 3) : ⟪![u,v,w] i,z⟫_ℝ = 0 := by
      unfold z
      rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_smul_right]
      exact sub_eq_zero.mpr (congrArg (fun x : V => x i) eq)
    have a : ⟪u,z⟫_ℝ = 0 := orth 0
    have b : ⟪v,z⟫_ℝ = 0 := orth 1
    have c : ⟪w,z⟫_ℝ = 0 := orth 2
    have zero : ⟪z,z⟫_ℝ = 0 := by
      change ⟪s • u - (w + t • v),z⟫_ℝ = 0
      rw [inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,a,b,c]
      ring
    exact sub_eq_zero.mp (inner_self_eq_zero.mp zero)
  intro eq
  ext i
  change s * ⟪![u,v,w] i,u⟫_ℝ = ⟪![u,v,w] i,w⟫_ℝ + t * ⟪![u,v,w] i,v⟫_ℝ
  rw [← real_inner_smul_right,eq,inner_add_right,real_inner_smul_right]

theorem dot {D : I → I → ℚ} {p : I → E}
    (h : ∀ i j, ‖p i-p j‖^2 = (D i j : ℝ)) (i j k l : I) :
    (Atlas.qdot D i j k l : ℝ) = ⟪p i-p j,p k-p l⟫_ℝ := by
  unfold Atlas.qdot
  push_cast
  rw [← h,← h,← h,← h]
  simp only [norm_sub_sq_real,inner_sub_left,inner_sub_right]
  ring

theorem row_real {D : I → I → ℚ} {p : I → E}
    (h : ∀ i j, ‖p i-p j‖^2 = (D i j : ℝ)) (a b c d : I) (i : Fin 3) :
    Vec.realize (fun r => (Atlas.Segment.entries D a b c d r : ℝ)) (Atlas.Segment.row i) =
      row (p b-p a) (p d-p c) (p c-p a) (p (![b,d,c] i)-p (![a,c,a] i)) := by
  ext j
  change (Atlas.qdot D (![b,d,c] j) (![a,c,a] j) (![b,d,c] i) (![a,c,a] i) : ℝ) = _
  rw [dot h]
  fin_cases j <;> rfl

end Gram

theorem separatedQ_iff {D : I → I → ℚ} {p : I → E}
    (h : ∀ i j, ‖p i-p j‖^2 = (D i j : ℝ)) (a b c d : I) :
    Atlas.separatedQ D a b c d = true ↔
      ∀ s t : ℝ, s ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 →
        p a + s • (p b-p a) ≠ p c + t • (p d-p c) := by
  rw [Atlas.separatedQ,Formula.check_iff,Atlas.Segment.test,Formula.Holds,contactTest_iff,
    Gram.row_real h,Gram.row_real h,Gram.row_real h]
  change (¬ meets (Gram.row _ _ _ (p b-p a)) (Gram.row _ _ _ (p d-p c))
    (Gram.row _ _ _ (p c-p a))) ↔ _
  simp only [meets,Gram.zero_iff]
  constructor
  · intro f s t hs ht e
    refine f ⟨s,t,hs,ht,?_⟩
    apply add_left_cancel (a:=p a)
    rw [e,← add_assoc,add_sub_cancel]
  rintro f ⟨s,t,hs,ht,e⟩
  apply f s t hs ht
  rw [e,← add_assoc,add_sub_cancel]

theorem separatedM_spec {D : I → I → ℚ} {p : I → E}
    (h : ∀ i j, ‖p i-p j‖^2 = (D i j : ℝ)) (a b c d : I) :
    let m := Atlas.separatedM D a b c d
    (m.out = true ↔ ∀ s t : ℝ, s ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 →
      p a + s • (p b-p a) ≠ p c + t • (p d-p c)) ∧ m.steps = 2043 := by
  exact ⟨by rw [Atlas.separatedM_out,separatedQ_iff h],Atlas.separatedM_steps ..⟩

assert_kernel_only Gram.zero_iff
assert_kernel_only Gram.dot
assert_kernel_only Gram.row_real
assert_kernel_only separatedQ_iff
assert_kernel_only separatedM_spec
end
end TetraStereo.Combinatorics.Universal.Mode
