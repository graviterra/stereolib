import TetraStereo.Combinatorics.UniversalFlipMotion
import TetraStereo.Combinatorics.UniversalFlipPlanePucker

/-!
# The four-ring motion criterion already enforces embedding

Project onto each diagonal. Every two-edge path joining its endpoints
is strictly monotone in that projection whenever the squared diagonal
exceeds the spread of the squared edge lengths. Consequently adjacent
lines intersect only at their shared vertex, and the line between
opposite edge midpoints provides a quantitative separating axis for
the two edges. These statements hold throughout space, including at
the planar poses used to reverse orientation.
-/

namespace TetraStereo.Combinatorics.Universal.FlipPlane

open HexagonStrip UniversalStereo Set
open scoped InnerProductSpace

variable {A B C D : V} {l L : ℝ}

private theorem rev {X Y : V} (h : ‖X-Y‖^2 ∈ Icc l L) : ‖Y-X‖^2 ∈ Icc l L := by
  rw [norm_sub_rev]
  exact h

private theorem projection (ab : ‖A-B‖^2 ∈ Icc l L) (bc : ‖B-C‖^2 ∈ Icc l L) :
    (‖A-C‖^2 - (L-l))/2 ≤ ⟪A-B,A-C⟫_ℝ ∧
    (‖A-C‖^2 - (L-l))/2 ≤ ⟪B-C,A-C⟫_ℝ := by
  have x := norm_sub_sq_real (A-B) (A-C)
  have y := norm_sub_sq_real (B-C) (A-C)
  rw [show A-B-(A-C) = C-B by module, norm_sub_rev C B] at x
  rw [show B-C-(A-C) = B-A by module, norm_sub_rev B A] at y
  exact ⟨by linarith only [x,ab.1,bc.2],by linarith only [y,ab.2,bc.1]⟩

private theorem interpolate {A B N : V} {δ s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (ha : δ ≤ ⟪A,N⟫_ℝ) (hb : δ ≤ ⟪B,N⟫_ℝ) :
    δ ≤ ⟪(1-s) • A + s • B,N⟫_ℝ := by
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hs.2),
    mul_le_mul_of_nonneg_left hb hs.1]

/-- Twice the vector from the CD midpoint to the AB midpoint supplies a
separating axis. The projection bound holds for all pairs of edge points. -/
theorem separation_bound
    (ab : ‖A-B‖^2 ∈ Icc l L) (bc : ‖B-C‖^2 ∈ Icc l L)
    (cd : ‖C-D‖^2 ∈ Icc l L) (da : ‖D-A‖^2 ∈ Icc l L)
    {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    min (‖A-C‖^2) (‖B-D‖^2) - (L-l) ≤
      ⟪A + s • (B-A) - (C + t • (D-C)),A+B-(C+D)⟫_ℝ := by
  let δ := min (‖A-C‖^2) (‖B-D‖^2) - (L-l)
  have u : δ / 2 ≤ (‖A-C‖^2 - (L-l)) / 2 :=
    div_le_div_of_nonneg_right (sub_le_sub_right (min_le_left _ _) _) (by norm_num)
  have v : δ / 2 ≤ (‖B-D‖^2 - (L-l)) / 2 :=
    div_le_div_of_nonneg_right (sub_le_sub_right (min_le_right _ _) _) (by norm_num)
  have f := u.trans (projection (rev da) (rev cd)).1
  have g := u.trans (projection ab bc).2
  have h := v.trans (projection (rev ab) (rev da)).2
  have k := v.trans (projection bc cd).1
  have ac : δ ≤ ⟪A-C,A+B-(C+D)⟫_ℝ := by
    rw [real_inner_comm,show A+B-(C+D) = (A-D)+(B-C) by module,inner_add_left]
    linarith only [f,g]
  have bd : δ ≤ ⟪B-D,A+B-(C+D)⟫_ℝ := by
    rw [real_inner_comm,show A+B-(C+D) = (A-D)+(B-C) by module,inner_add_left]
    linarith only [h,k]
  have ad : δ ≤ ⟪A-D,A+B-(C+D)⟫_ℝ := by
    rw [show A+B-(C+D) = (A-C)+(B-D) by module,inner_add_right]
    linarith only [f,h]
  have bcProj : δ ≤ ⟪B-C,A+B-(C+D)⟫_ℝ := by
    rw [show A+B-(C+D) = (A-C)+(B-D) by module,inner_add_right]
    linarith only [g,k]
  rw [show A + s • (B-A) - (C + t • (D-C)) =
    (1-s) • ((1-t) • (A-C) + t • (A-D)) + s • ((1-t) • (B-C) + t • (B-D)) by module]
  exact interpolate hs (interpolate ht ac ad) (interpolate ht bcProj bd)

private theorem separated (ac : L-l < ‖A-C‖^2) (bd : L-l < ‖B-D‖^2)
    (ab : ‖A-B‖^2 ∈ Icc l L) (bc : ‖B-C‖^2 ∈ Icc l L)
    (cd : ‖C-D‖^2 ∈ Icc l L) (da : ‖D-A‖^2 ∈ Icc l L) : Separated A B C D := by
  intro s t hs ht eq
  have pos := (sub_pos.mpr (lt_min ac bd)).trans_le (separation_bound ab bc cd da hs ht)
  rw [eq,sub_self,inner_zero_left] at pos
  exact (lt_irrefl _) pos

private theorem unique_parameters {a b c d s t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (u : (1-s)*a = t*(-b)) (v : (1-s)*(-c) = t*(-d)) :
    s = 1 ∧ t = 0 := by
  have pos := add_pos (mul_pos ha hd) (mul_pos hb hc)
  have eq : (1-s)*(a*d+b*c) = 0 := by linear_combination d*u - b*v
  have zero := (mul_eq_zero.mp eq).resolve_right pos.ne'
  rw [zero,zero_mul] at u
  exact ⟨(sub_eq_zero.mp zero).symm,(mul_eq_zero.mp u.symm).resolve_right (neg_ne_zero.mpr hb.ne')⟩

/-- The directions BA and BC have opposite signs along AC, but the
same sign along BD. Thus the supporting lines are distinct. -/
private theorem adjacent (ac : L-l < ‖A-C‖^2) (bd : L-l < ‖B-D‖^2)
    (ab : ‖A-B‖^2 ∈ Icc l L) (bc : ‖B-C‖^2 ∈ Icc l L)
    (cd : ‖C-D‖^2 ∈ Icc l L) (da : ‖D-A‖^2 ∈ Icc l L) : Adjacent A B C := by
  intro s t eq
  have hu := half_pos (sub_pos.mpr ac)
  have hv := half_pos (sub_pos.mpr bd)
  have e : (1-s) • (A-B) = t • (C-B) := by linear_combination (norm := module) eq
  have u := congrArg (fun z : V => ⟪z,A-C⟫_ℝ) e
  have v := congrArg (fun z : V => ⟪z,B-D⟫_ℝ) e
  simp only [real_inner_smul_left] at u v
  rw [← neg_sub B C,inner_neg_left] at u
  rw [← neg_sub B A,← neg_sub B C,inner_neg_left,inner_neg_left] at v
  exact unique_parameters (hu.trans_le (projection ab bc).1) (hu.trans_le (projection ab bc).2)
    (hv.trans_le (projection (rev ab) (rev da)).1) (hv.trans_le (projection bc cd).1) u v

theorem Fits.embedded {p : Pose} {u U v W : ℝ}
    (hp : Fits l L u U v W p) (ac : L-l < u) (bd : L-l < v) : Embedded p := by
  obtain ⟨a,b,c,d,h,k⟩ := hp
  have e := ac.trans_le h.1
  have f := bd.trans_le k.1
  have e' := ac.trans_le (rev h).1
  have f' := bd.trans_le (rev k).1
  exact ⟨separated e f a b c d,separated f e' b c d a,
    adjacent f' e d a b c,adjacent e f a b c d,
    adjacent f e' b c d a,adjacent e' f' c d a b⟩

assert_kernel_only separation_bound
assert_kernel_only Fits.embedded

end TetraStereo.Combinatorics.Universal.FlipPlane

namespace TetraStereo.Combinatorics.Universal.Flip

open UniversalStereo.Shape

/-- Requiring embedding at every instant leaves the exact distance
criterion for a four-ring motion unchanged. -/
theorem ring_motion_embedded {p q : Pose} {l L u U v W : ℝ}
    (hp : FlipPlane.Fits l L u U v W p) (hq : FlipPlane.Fits l L u U v W q)
    (ac : L-l < u) (bd : L-l < v) :
    JoinedIn {r | FlipPlane.Fits l L u U v W r ∧ FlipPlane.Embedded r} p q ↔
      0 ≤ orient p * orient q ∨ 4*l ≤ U+W := by
  rw [← ring_motion hp hq ac bd]
  exact ⟨fun h => h.mono (fun _ hr => hr.1),
    fun h => h.mono (fun _ hr => ⟨hr,FlipPlane.Fits.embedded hr ac bd⟩)⟩

assert_kernel_only ring_motion_embedded

end TetraStereo.Combinatorics.Universal.Flip
