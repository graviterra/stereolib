import TetraStereo.Combinatorics.UniversalFlipPlaneEmbeddedHigh

/-!
# Optimal opposite bond clearance for a common diagonal floor

Let the four squared bond lengths lie in [l,L] with 0 < l, and both
squared diagonals be at least d in [L-l,2L]. The least possible
squared separation of points on opposite bonds is attained.

Up to d = L+l the minimizing points can be midpoints. Above L+l they
can be neighboring vertices of an isosceles trapezoid, first with
squared base l, then with squared base (d-L)²/L. Both constructions
have **both** squared diagonals exactly d, so the optimum is unaffected
by imposing independent upper bounds at or above d.
-/

namespace TetraStereo.Combinatorics.Universal.FlipPlane

open HexagonStrip Set
noncomputable section

variable {s t l L d : ℝ}

def trapezoid (a b z : ℝ) : Pose :=
  ![!₂[b/2,z,0],!₂[a/2,0,0],!₂[-a/2,0,0],!₂[-b/2,z,0]]

private theorem dimensions_trapezoid (a b z : ℝ) :
    let p := trapezoid a b z
    ‖p 0-p 1‖^2 = ((b-a)/2)^2+z^2 ∧ ‖p 1-p 2‖^2 = a^2 ∧
    ‖p 2-p 3‖^2 = ((b-a)/2)^2+z^2 ∧ ‖p 3-p 0‖^2 = b^2 ∧
    ‖p 0-p 2‖^2 = ((b+a)/2)^2+z^2 ∧ ‖p 1-p 3‖^2 = ((b+a)/2)^2+z^2 := by
  simp only [normXYZ]
  simp [trapezoid]
  repeat' apply And.intro
  all_goals ring

/-- The short base has length a, the long one b. The product ab = d-L
fixes the squared diagonals, and b² ≤ L forces a² ≥ (d-L)²/L. -/
theorem clearance_long_attained (hl : 0 < l) (order : l ≤ L) (lo : L+l ≤ d) (hi : d ≤ 2*L) :
    ∃ p : Pose, Fits l L d d d d p ∧ ‖p 1-p 2‖^2 = max l ((d-L)^2/L) := by
  have hL := hl.trans_le order
  let m := max l ((d-L)^2/L)
  have lm : l ≤ m := le_max_left _ _
  have md : m ≤ d-L := by
    refine max_le (by linarith only [lo]) ((div_le_iff₀ hL).mpr ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by linarith only [hi]) (by linarith only [lo,hl])
  have ml : m ≤ L := by linarith only [md,hi]
  let a := Real.sqrt m
  let b := (d-L)/a
  have mpos := hl.trans_le lm
  have apos : 0 < a := Real.sqrt_pos.mpr mpos
  have aa : a^2 = m := Real.sq_sqrt mpos.le
  have ab : a*b = d-L := mul_div_cancel₀ _ apos.ne'
  have ab' : a ≤ b := by
    apply (mul_le_mul_iff_right₀ apos).mp
    rw [ab,← sq,aa]
    exact md
  have short : l ≤ b^2 := by
    rw [← aa] at lm
    exact lm.trans ((sq_le_sq₀ apos.le (apos.le.trans ab')).mpr ab')
  have long : b^2 ≤ L := by
    apply (mul_le_mul_iff_right₀ mpos).mp
    rw [← aa,← mul_pow,ab,aa]
    exact (div_le_iff₀ hL).mp (le_max_right _ _)
  let z := Real.sqrt (L-((b-a)/2)^2)
  have zz : z^2 = L-((b-a)/2)^2 := by
    apply Real.sq_sqrt
    apply sub_nonneg.mpr
    apply le_trans _ long
    exact (sq_le_sq₀ (by linarith only [ab']) (apos.le.trans ab')).mpr
      (by linarith only [apos,ab'])
  have side : ((b-a)/2)^2+z^2 = L := by linarith only [zz]
  have diag : ((b+a)/2)^2+z^2 = d := by linarith only [ab,zz]
  obtain ⟨e,f,g,h,i,j⟩ := dimensions_trapezoid a b z
  refine ⟨trapezoid a b z,?_,f.trans aa⟩
  rw [Fits,e,f,g,h,i,j,side,diag,aa]
  exact ⟨right_mem_Icc.mpr order,⟨lm,ml⟩,right_mem_Icc.mpr order,⟨short,long⟩,
    left_mem_Icc.mpr le_rfl,left_mem_Icc.mpr le_rfl⟩

/-- Sharp squared separation in the physical range 0 < l ≤ L and
L-l ≤ d ≤ 2L. The arguments are squared lengths. -/
def clearanceSq (l L d : ℝ) : ℝ :=
  if d ≤ L+l then (d-(L-l))/2 else max l ((d-L)^2/L)

theorem Fits.clearance_sq {u U v W : ℝ} {p : Pose}
    (hp : Fits l L u U v W p) (hl : 0 < l)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    clearanceSq l L (min u v) ≤
      ‖p 0 + s • (p 1-p 0) - (p 2 + t • (p 3-p 2))‖^2 ∧
    clearanceSq l L (min u v) ≤
      ‖p 1 + s • (p 2-p 1) - (p 3 + t • (p 0-p 3))‖^2 := by
  have base := hp.clearance hs ht
  unfold clearanceSq
  split_ifs with lo
  · rw [min_eq_right (show (min u v - (L-l))/2 ≤ l by linarith only [lo])] at base
    exact base
  rw [min_eq_left (show l ≤ (min u v - (L-l))/2 by linarith only [lo])] at base
  obtain ⟨a,b,c,e,f,g⟩ := hp
  have ac := (min_le_left u v).trans f.1
  have bd := (min_le_right u v).trans g.1
  have ca := ac
  rw [norm_sub_rev] at ca
  have hL := hl.trans_le (a.1.trans a.2)
  have hd : L ≤ min u v := by linarith only [lo,hl]
  exact ⟨max_le base.1 (clearance_long a.2 b.2 c.2 e.2 ac bd hL hd hs ht),
    max_le base.2 (clearance_long b.2 c.2 e.2 a.2 bd ca hL hd hs ht)⟩

theorem clearance_sq_attained (hl : 0 < l) (order : l ≤ L) (lo : L-l ≤ d) (hi : d ≤ 2*L) :
    ∃ p : Pose, Fits l L d d d d p ∧ ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1,
      ‖p 0 + s • (p 1-p 0) - (p 2 + t • (p 3-p 2))‖^2 = clearanceSq l L d := by
  unfold clearanceSq
  split_ifs with low
  · obtain ⟨p,hp,h⟩ := clearance_attained order lo low
    exact ⟨p,hp,1/2,by norm_num,1/2,by norm_num,h⟩
  obtain ⟨p,hp,h⟩ := clearance_long_attained hl order (le_of_not_ge low) hi
  refine ⟨p,hp,1,by simp,0,by simp,?_⟩
  simpa using h

assert_kernel_only clearance_long_attained
assert_kernel_only Fits.clearance_sq
assert_kernel_only clearance_sq_attained

end
end TetraStereo.Combinatorics.Universal.FlipPlane
