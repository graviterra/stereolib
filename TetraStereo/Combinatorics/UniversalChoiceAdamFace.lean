import TetraStereo.Combinatorics.UniversalChoiceAdamLocal

/-!
# Unmeasured bridgehead–secondary distances are linearly stable

On each triangular face there are three missing squared distances.
Add two of them and the squared difference of their edge residuals.
This gives the same six measured bond squares in every pair sum,
corrected by just two measured dots. Three pair sums determine each
missing entry. The error is linear in the local tolerances even if
positions move by their square roots in extra dimensions.
-/

namespace TetraStereo.Combinatorics.Universal.Choice.Adam

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The signed remainder from inverting three pair sums. -/
theorem correction (a b c : V) :
    -(3 * (‖a‖^2 + ‖b‖^2 + ‖c‖^2)) ≤ ‖c-b‖^2 - ‖a-b‖^2 - ‖a-c‖^2 ∧
    ‖c-b‖^2 - ‖a-b‖^2 - ‖a-c‖^2 ≤ ‖a‖^2 + ‖b‖^2 + ‖c‖^2 := by
  have t := sq_nonneg ‖a+b+c‖
  have u := sq_nonneg ‖c-b‖
  have v := sq_nonneg ‖a+a-(b+c)‖
  have w := sq_nonneg ‖b+c‖
  simp only [norm_sub_sq_real,norm_add_sq_real,inner_add_left,inner_add_right,
    real_inner_self_eq_norm_sq,real_inner_comm] at t u v w ⊢
  exact ⟨by linarith only [t,u],by linarith only [v,w,sq_nonneg ‖a‖]⟩

omit [InnerProductSpace ℝ V] in
theorem residual_flip (m p q x : V) : residual m q p x = residual m p q x := by
  rw [residual,residual,add_comm (q-m)]

theorem face_pair (m p q r x y u : V) :
    ‖p-u‖^2 + ‖q-y‖^2 + ‖residual m q r u - residual m p r y‖^2 =
    bridge p q x + bridge p r y + bridge q r u -
      2 * (⟪p-x,q-x⟫_ℝ + ⟪y-r,u-r⟫_ℝ) := by
  have he : residual m q r u - residual m p r y = (u-q)-(y-p) := by
    unfold residual; abel
  rw [he,bridge,bridge,bridge]
  simp only [norm_sub_sq_real,inner_sub_left,inner_sub_right,
    real_inner_self_eq_norm_sq,real_inner_comm]
  ring

variable {δ η : ℝ} {m p q r s x y z u v w : V}

theorem Link.bridge_close (h : Link δ η p q x) :
    |bridge p q x - 2| ≤ 2*δ := by
  obtain ⟨a,b⟩ := abs_le.mp h.left
  obtain ⟨c,d⟩ := abs_le.mp h.right
  rw [abs_le,bridge]
  constructor <;> linarith

def Across (δ η : ℝ) (p u : V) :=
  -(12*δ + 33*η) ≤ ‖p-u‖^2 - 11/3 ∧ ‖p-u‖^2 - 11/3 ≤ 6*δ + 15*η

theorem face_bound (a : Link δ η p q x) (b : Link δ η p r y)
    (c : Link δ η q r u) (d : Angle η p x y) (e : Angle η q x u) (f : Angle η r y u)
    (cap : ‖residual m q r u‖^2 + ‖residual m p r y‖^2 + ‖residual m p q x‖^2 ≤
        6*δ + 18*η) : Across δ η p u := by
  have ab := face_pair m p q r x y u
  have ac := face_pair m p r q y x u
  have bc := face_pair m q r p u x y
  rw [residual_flip m q r u,show bridge r q u = bridge q r u by unfold bridge; ring] at ac
  rw [residual_flip m p r y,residual_flip m p q x,
    norm_sub_rev (residual m p r y),show bridge q p x = bridge p q x by unfold bridge; ring,
    show bridge r p y = bridge p r y by unfold bridge; ring] at bc
  have corr := correction (residual m q r u) (residual m p r y) (residual m p q x)
  unfold Across
  constructor <;> linarith only [ab,ac,bc,corr.1,corr.2,cap,abs_le.mp a.bridge_close,
    abs_le.mp b.bridge_close,abs_le.mp c.bridge_close,abs_le.mp a.corner,abs_le.mp b.corner,
    abs_le.mp c.corner,abs_le.mp d,abs_le.mp e,abs_le.mp f]

theorem Local.across (h : Local δ η p q r s x y z u v w) : Across δ η p u := by
  let m := centroid p q r s
  apply face_bound (m := m) h.pq h.pr h.qr h.fp.xy h.fq.xy h.fr.xy
  have he : edgeSquares m p q r s x y z u v w ≤ 6*δ + 18*η := h.edge_bound
  unfold edgeSquares at he
  linarith only [he,sq_nonneg ‖residual m p s z‖,sq_nonneg ‖residual m q s v‖,
    sq_nonneg ‖residual m r s w‖]

theorem Local.across_exact (h : Local 0 0 p q r s x y z u v w) : ‖p-u‖^2 = 11/3 := by
  linarith only [h.across.1,h.across.2]

theorem Local.excludes (h : Local δ η p q r s x y z u v w)
    (small : 6*δ + 15*η < 1/3) : ‖p-u‖ < 2 := by
  by_contra! far
  nlinarith only [h.across.2,small,far]

assert_kernel_only correction
assert_kernel_only face_pair
assert_kernel_only face_bound
assert_kernel_only Local.across
assert_kernel_only Local.across_exact
assert_kernel_only Local.excludes

end TetraStereo.Combinatorics.Universal.Choice.Adam
