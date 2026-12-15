import TetraStereo.Combinatorics.UniversalChoiceAdamStress

/-!
# Stability from local bond and angle measurements

The tolerances are on squared bond lengths and on unnormalized dot
products of outgoing bonds. Every bond occurs in three local angles.
That incidence count gives a smaller bound than estimating all eighteen
two-step spans independently. Only the upper limits enter this bound.
-/

namespace TetraStereo.Combinatorics.Universal.Choice.Adam

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def Bond (δ : ℝ) (p x : V) := |‖x-p‖^2 - 1| ≤ δ
def Angle (η : ℝ) (p x y : V) := |⟪x-p,y-p⟫_ℝ + 1/3| ≤ η

structure Link (δ η : ℝ) (p q x : V) : Prop where
  left : Bond δ p x
  right : Bond δ q x
  corner : Angle η x p q

structure Star (η : ℝ) (p x y z : V) : Prop where
  xy : Angle η p x y
  xz : Angle η p x z
  yz : Angle η p y z

structure Local (δ η : ℝ) (p q r s x y z u v w : V) : Prop where
  pq : Link δ η p q x
  pr : Link δ η p r y
  ps : Link δ η p s z
  qr : Link δ η q r u
  qs : Link δ η q s v
  rs : Link δ η r s w
  fp : Star η p x y z
  fq : Star η q x u v
  fr : Star η r y u w
  fs : Star η s z v w

variable {δ η : ℝ} {p q r s x y z u v w : V}

theorem angle_span (p x y : V) :
    ‖x-y‖^2 = ‖x-p‖^2 + ‖y-p‖^2 - 2 * ⟪x-p,y-p⟫_ℝ := by
  rw [← sub_sub_sub_cancel_right x y p,norm_sub_sq_real]
  ring

theorem Angle.flip (h : Angle η p x y) : Angle η p y x := by
  rwa [Angle,real_inner_comm]

theorem Link.flip (h : Link δ η p q x) : Link δ η q p x :=
  ⟨h.right,h.left,h.corner.flip⟩

theorem Angle.span (h : Angle η p x y) (a : Bond δ p x) (b : Bond δ p y) :
    |‖x-y‖^2 - 8/3| ≤ 2*δ + 2*η := by
  rw [angle_span p,abs_le]
  obtain ⟨l,r⟩ := abs_le.mp h
  obtain ⟨s,t⟩ := abs_le.mp a
  obtain ⟨u,v⟩ := abs_le.mp b
  constructor <;> linarith

omit [InnerProductSpace ℝ V] in
theorem Bond.flip (h : Bond δ p x) : Bond δ x p := by rwa [Bond,norm_sub_rev]

theorem Link.span (h : Link δ η p q x) : |‖p-q‖^2 - 8/3| ≤ 2*δ + 2*η :=
  h.corner.span h.left.flip h.right.flip

theorem Link.bound (h : Link δ η p q x) :
    2 * bridge p q x - ‖p-q‖^2 ≤ 4/3 + 2*δ + 2*η := by
  rw [bridge,angle_span x p q,norm_sub_rev p x,norm_sub_rev q x]
  linarith only [(abs_le.mp h.left).2,(abs_le.mp h.right).2,(abs_le.mp h.corner).2]

theorem Star.bound (h : Star η p x y z) :
    2 * (‖x-p‖^2 + ‖y-p‖^2 + ‖z-p‖^2) - fan x y z ≤ -2 + 6*η := by
  rw [fan,angle_span p x y,angle_span p x z,angle_span p y z]
  linarith only [(abs_le.mp h.xy).2,(abs_le.mp h.xz).2,(abs_le.mp h.yz).2]

theorem Local.gap_le (h : Local δ η p q r s x y z u v w) :
    gap p q r s x y z u v w ≤ 12*δ + 36*η := by
  have a := h.pq.bound
  have b := h.pr.bound
  have c := h.ps.bound
  have d := h.qr.bound
  have e := h.qs.bound
  have f := h.rs.bound
  unfold gap bondSum spanSum
  unfold bridge at a b c d e f ⊢
  linarith only [a,b,c,d,e,f,h.fp.bound,h.fq.bound,h.fr.bound,h.fs.bound]

theorem Local.stability (h : Local δ η p q r s x y z u v w) :
    let m := centroid p q r s
    2 * edgeSquares m p q r s x y z u v w + headSquares m p q r s x y z u v w ≤
      12*δ + 36*η :=
  (stress p q r s x y z u v w).le.trans h.gap_le

theorem Local.edge_bound (h : Local δ η p q r s x y z u v w) :
    edgeSquares (centroid p q r s) p q r s x y z u v w ≤ 6*δ + 18*η := by
  have nn := (squares_nonneg (centroid p q r s) p q r s x y z u v w).2
  linarith only [h.stability,nn]

/-- A distance-only bound is available even without dot products. -/
theorem metric_stability (hb : bondSum p q r s x y z u v w ≤ 12 * (1+δ))
    (hs : 18 * (8/3-η) ≤ spanSum p q r s x y z u v w) :
    let m := centroid p q r s
    2 * edgeSquares m p q r s x y z u v w + headSquares m p q r s x y z u v w ≤
      48*δ + 18*η := by
  apply (stress p q r s x y z u v w).le.trans
  unfold gap
  linarith only [hb,hs]

def Reconstructed (m p q r s x y z u v w : V) :=
  x-m = (p-m)+(q-m) ∧ y-m = (p-m)+(r-m) ∧ z-m = (p-m)+(s-m) ∧
  u-m = (q-m)+(r-m) ∧ v-m = (q-m)+(s-m) ∧ w-m = (r-m)+(s-m)

theorem reconstruct_of_gap (h : gap p q r s x y z u v w ≤ 0) :
    Reconstructed (centroid p q r s) p q r s x y z u v w := by
  let m := centroid p q r s
  have hs : edgeSquares m p q r s x y z u v w ≤ 0 := by
    have nn := (squares_nonneg m p q r s x y z u v w).2
    change headSquares (centroid p q r s) p q r s x y z u v w ≥ 0 at nn
    unfold m
    linarith only [stress p q r s x y z u v w,nn,h]
  unfold edgeSquares residual at hs
  unfold Reconstructed
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    apply sub_eq_zero.mp <;> apply norm_eq_zero.mp <;> apply sq_eq_zero_iff.mp <;>
    linarith! only [hs,sq_nonneg ‖residual m p q x‖,sq_nonneg ‖residual m p r y‖,
      sq_nonneg ‖residual m p s z‖,sq_nonneg ‖residual m q r u‖,
      sq_nonneg ‖residual m q s v‖,sq_nonneg ‖residual m r s w‖]

theorem Local.reconstruct (h : Local 0 0 p q r s x y z u v w) :
    Reconstructed (centroid p q r s) p q r s x y z u v w :=
  reconstruct_of_gap (h.gap_le.trans (by norm_num))

assert_kernel_only Angle.span
assert_kernel_only Link.span
assert_kernel_only Local.gap_le
assert_kernel_only Local.stability
assert_kernel_only Local.edge_bound
assert_kernel_only metric_stability
assert_kernel_only reconstruct_of_gap
assert_kernel_only Local.reconstruct

end TetraStereo.Combinatorics.Universal.Choice.Adam
