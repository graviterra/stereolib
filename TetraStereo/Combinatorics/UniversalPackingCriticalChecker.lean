import TetraStereo.Combinatorics.UniversalPackingCriticalGram

/-!
# Two orthogonal spans at a shared contact

For four points on a unit sphere, a checkerboard of cross distances
makes the pair of sums orthogonal to the pair of differences. In three
dimensions at least one of these two pairs is linearly dependent. The
nondegenerate branch eliminates the tolerance entirely.
-/
namespace TetraStereo.Combinatorics.Universal.Packing.Critical
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

private theorem block {u v y : V} (x : V) (uy : ⟪u,y⟫_ℝ = 0) (vy : ⟪v,y⟫_ℝ = 0) :
    (⟪u,u⟫_ℝ*⟪v,v⟫_ℝ-⟪u,v⟫_ℝ^2)*⟪x,y⟫_ℝ = det u v x * det u v y := by
  rw [HexagonOrbit.mixed_gram,uy,vy,real_inner_comm u v]
  ring

theorem orthogonal_spans {u v x y : V} (ux : ⟪u,x⟫_ℝ = 0) (vx : ⟪v,x⟫_ℝ = 0)
    (uy : ⟪u,y⟫_ℝ = 0) (vy : ⟪v,y⟫_ℝ = 0) :
    (⟪u,u⟫_ℝ*⟪v,v⟫_ℝ-⟪u,v⟫_ℝ^2)*(⟪x,x⟫_ℝ*⟪y,y⟫_ℝ-⟪x,y⟫_ℝ^2) = 0 := by
  let g := ⟪u,u⟫_ℝ*⟪v,v⟫_ℝ-⟪u,v⟫_ℝ^2
  by_cases e : g = 0
  · exact mul_eq_zero_of_left e _
  apply mul_left_cancel₀ e
  calc
    _ = (g*⟪x,x⟫_ℝ)*(g*⟪y,y⟫_ℝ)-(g*⟪x,y⟫_ℝ)^2 := by unfold g; ring
    _ = _ := by
      unfold g
      rw [block x ux vx,block y uy vy,block x uy vy]
      ring

variable {γ w s t : ℝ} {A B C D P Q M : V}

theorem unit_checker (a : ⟪A,A⟫_ℝ = 1) (b : ⟪B,B⟫_ℝ = 1)
    (c : ⟪C,C⟫_ℝ = 1) (d : ⟪D,D⟫_ℝ = 1)
    (ab : ⟪A,B⟫_ℝ = γ-w/4) (cd : ⟪C,D⟫_ℝ = γ-w/4)
    (ad : ⟪A,D⟫_ℝ = γ+w/4) (cb : ⟪C,B⟫_ℝ = γ+w/4)
    (ac : ⟪A,C⟫_ℝ = 1-s/2) (bd : ⟪B,D⟫_ℝ = 1-t/2) :
    (s*t-w^2)*((4-s)*(4-t)-16*γ^2) = 0 := by
  have e : (⟪A-C,A-C⟫_ℝ*⟪B-D,B-D⟫_ℝ-⟪A-C,B-D⟫_ℝ^2)*
      (⟪A+C,A+C⟫_ℝ*⟪B+D,B+D⟫_ℝ-⟪A+C,B+D⟫_ℝ^2) = 0 := by
    apply orthogonal_spans <;>
      simp only [inner_sub_left,inner_add_right,real_inner_comm A B,real_inner_comm A C,
        real_inner_comm B D,real_inner_comm A D,real_inner_comm C B,real_inner_comm C D,
        a,b,c,d,ab,ad,cd,cb] <;> ring
  simp only [inner_sub_left,inner_add_left,inner_sub_right,inner_add_right,real_inner_comm A C,
    real_inner_comm B D,a,b,c,d,ab,ad,cd,cb,ac,bd] at e
  linear_combination e

private theorem dot {a b m : V} (ha : ‖a-m‖^2 = 1) (hb : ‖b-m‖^2 = 1) :
    ⟪a-m,b-m⟫_ℝ = 1-‖a-b‖^2/2 := by
  rw [← sub_sub_sub_cancel_right a b m,norm_sub_sq_real,ha,hb]
  ring

structure Checker (γ w : ℝ) (P Q A B M : V) : Prop where
  p : ‖P-M‖^2 = 1
  q : ‖Q-M‖^2 = 1
  a : ‖A-M‖^2 = 1
  b : ‖B-M‖^2 = 1
  pq : ‖P-Q‖^2 = 2-2*γ+w/2
  ab : ‖A-B‖^2 = 2-2*γ+w/2
  pb : ‖P-B‖^2 = 2-2*γ-w/2
  aq : ‖A-Q‖^2 = 2-2*γ-w/2

theorem Checker.factor (h : Checker γ w P Q A B M) :
    (‖P-A‖^2*‖Q-B‖^2-w^2)*((4-‖P-A‖^2)*(4-‖Q-B‖^2)-16*γ^2) = 0 := by
  apply unit_checker (A:=P-M) (B:=Q-M) (C:=A-M) (D:=B-M)
  · rw [real_inner_self_eq_norm_sq,h.p]
  · rw [real_inner_self_eq_norm_sq,h.q]
  · rw [real_inner_self_eq_norm_sq,h.a]
  · rw [real_inner_self_eq_norm_sq,h.b]
  · rw [dot h.p h.q,h.pq]; ring
  · rw [dot h.a h.b,h.ab]; ring
  · rw [dot h.p h.b,h.pb]; ring
  · rw [dot h.a h.q,h.aq]; ring
  · exact dot h.p h.a
  exact dot h.q h.b

theorem Checker.independent (h : Checker γ w P Q A B M)
    (ne : ‖P-A‖^2*‖Q-B‖^2 ≠ w^2) :
    (4-‖P-A‖^2)*(4-‖Q-B‖^2) = 16*γ^2 :=
  sub_eq_zero.mp ((mul_eq_zero.mp h.factor).resolve_left (sub_ne_zero.mpr ne))

theorem tetrahedral (h : Checker (-1/3) w P Q A B M) (pa : ‖P-A‖^2 = 1)
    (hw : 0 ≤ w) (h1 : w < 1) (sep : 1 ≤ ‖Q-B‖) : ‖Q-B‖^2 = 92/27 := by
  have e := h.independent (by rw [pa]; nlinarith)
  rw [pa] at e
  linarith

set_option maxHeartbeats 1000000 in
/-- The same two factors in the transverse determinant, valid for any
center of the span interval and both free side lengths. -/
theorem gram_factor {U : ℝ} (hU : 0 < U) (hc : U = 2-2*γ+w/2) (s t : ℝ) :
    gram (s-(s+w)^2/(4*U)) (t-(t+w)^2/(4*U)) (1-U/4)
      ((s+w)*(t+w)/(4*U)-w) ((s-w)/4) ((t-w)/4) =
    (s*t-w^2)*((4-s)*(4-t)-16*γ^2)/(16*U) := by
  unfold gram
  field_simp
  rw [hc]
  ring

assert_kernel_only gram_factor
assert_kernel_only orthogonal_spans
assert_kernel_only unit_checker
assert_kernel_only Checker.factor
assert_kernel_only Checker.independent
assert_kernel_only tetrahedral
end
end TetraStereo.Combinatorics.Universal.Packing.Critical
