import TetraStereo.Combinatorics.UniversalMolResonancePhaseSeamAux

/-!
# Ground energy and dimension on the entire z = x > 0 plane

At zero field the lower of two explicit energies wins. With nonnegative
base exchange, a single cubic sign test counts all real ground vectors.
At each of the two zeros a second singlet joins the triplet and singlet.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift
noncomputable section

def seamScore (x y : ℝ) := y * (3*x^2 + x*y - y^2)
def seamEnergy (x y : ℝ) :=
  min (A x y x) (-(x+y)/2 - Real.sqrt (x^2 - x*y + y^2))

private theorem score_r (x y : ℝ) : seamScore x y = y*r x y x := by
  unfold seamScore r
  ring

private theorem score_P (x y : ℝ) : P x y x 0 = seamScore x y := by
  rw [(seam_factor x y 0).1]
  unfold seamScore
  ring

private theorem r_nonneg (x y : ℝ) (hy : 0 ≤ y) (p : 0 ≤ seamScore x y) :
    0 ≤ 3*x^2+x*y-y^2 := by
  rcases hy.eq_or_lt with e|l
  · rw [← e]
    nlinarith only [sq_nonneg x]
  exact nonneg_of_mul_nonneg_right p l

theorem seam_scalar (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    A x y x - low x y x 0 = 0 ↔ 0 ≤ seamScore x y := by
  constructor
  · intro eq
    by_contra! lt
    rw [← score_P] at lt
    obtain ⟨u,hu,p⟩ := P_after x y x 0 hx le_rfl lt
    linarith only [eq,hu,low_zero_le x y x u p]
  · intro h
    have le := (le_low_zero x y x 0 hx.le hy hx le_rfl).mpr (by
      intro u hu
      rw [(seam_factor x y u).1]
      have hr := r_nonneg x y hy h
      have pos : 0 < u^2+4*x*u+3*x^2+x*y-y^2 := by
        linarith only [hr,sq_pos_of_pos hu,mul_pos hx hu]
      exact (mul_pos (add_pos_of_pos_of_nonneg hu hy) pos).ne')
    linarith only [le,low_zero_le_A x y x]

theorem seam_cubic (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    P x y x (A x y x - low x y x 0) = 0 ↔ seamScore x y ≤ 0 := by
  constructor
  · intro p
    rw [score_r]
    exact (diagonal_exists x y x hy hx rfl).mp ⟨_,sub_nonneg.mpr (low_zero_le_A x y x),p⟩
  · intro h
    rcases h.eq_or_lt with e|l
    · rw [(seam_scalar x y hx hy).mpr e.ge,score_P,e]
    exact (low_zero_root x y x hx.le hy hx).resolve_left
      (fun he => l.not_ge ((seam_scalar x y hx hy).mp he))

theorem seam_energy (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    low x y x 0 = seamEnergy x y := by
  let t := Real.sqrt (x^2 - x*y + y^2)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2 = x^2-x*y+y^2 := Real.sq_sqrt (by
    nlinarith only [sq_nonneg (x-y),sq_nonneg x,sq_nonneg y])
  unfold seamEnergy
  rcases le_or_gt 0 (seamScore x y) with hp|hn
  · have le : t ≤ 2*x := by
      by_contra! opp
      linarith only [ht2,r_nonneg x y hy hp,mul_pos (sub_pos.mpr opp)
        (show 0 < t+2*x by linarith only [hx,ht])]
    rw [min_eq_left (by unfold A; change -x-y/2-3*x/2 ≤ -(x+y)/2-t; linarith only [le])]
    exact (sub_eq_zero.mp ((seam_scalar x y hx hy).mpr hp)).symm
  let s := A x y x - low x y x 0
  have hs : 0 < s := lt_of_le_of_ne (sub_nonneg.mpr (low_zero_le_A x y x))
    (fun e => hn.not_ge ((seam_scalar x y hx hy).mp e.symm))
  have root : P x y x s = 0 := (seam_cubic x y hx hy).mpr hn.le
  rw [(seam_factor x y s).1] at root
  have hr := (mul_eq_zero.mp root).resolve_left (add_pos_of_pos_of_nonneg hs hy).ne'
  have eq : s + 2*x = t := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp _).resolve_right (show 0 < s+2*x+t by positivity).ne'
    linarith only [hr,ht2]
  have val : low x y x 0 = -(x+y)/2-t := by
    unfold s A at eq
    linarith only [eq]
  rw [min_eq_right (show -(x+y)/2-t ≤ A x y x by rw [← val]; exact low_zero_le_A x y x)]
  exact val

/-- Dimension one when the scalar singlet lies lower, four when the
shared cubic gives the ground level, and five when both mechanisms coincide. -/
theorem seam_dimension (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    Module.finrank ℝ (space x y x (seamEnergy x y)) =
      if seamScore x y < 0 then 4 else if seamScore x y = 0 then 5 else 1 := by
  have m := seam_count x y _ _ hx hy (sub_nonneg.mpr (low_zero_le_A x y x))
    (seam_scalar x y hx hy) (seam_cubic x y hx hy)
  rw [sub_sub_cancel,seam_energy x y hx hy] at m
  exact m

theorem seam_ground (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    PhysicalGround x y x 0 0 0 (seamEnergy x y) ∧
    ((∀ m : Fin 3, PhysicalGround x y x 0 1 ((m.val : ℝ)-1) (seamEnergy x y)) ↔
      seamScore x y ≤ 0) := by
  obtain ⟨a,b,_⟩ := zero_field x y x hx.le hy hx
  rw [test,if_neg (lt_irrefl x),if_pos rfl,← score_r] at a b
  have e := seam_energy x y hx hy
  constructor
  · have win := (diagram x y x 0 0).mp (a.mpr (le_max_left _ _))
    rw [ground_levels,zero_mul,add_zero,← e,abs_zero,zero_mul]
    refine ⟨?_,win,rfl,rfl⟩
    obtain ⟨k,hk,v⟩ := (bottom_isLeast (matrices x y x) 0).1
    exact ⟨⟨k,0⟩,hk,by simp [mag,hk],v⟩
  constructor
  · intro f
    exact (le_max_right _ _).trans (b.mp ⟨_,_,f 0⟩)
  intro h m
  have he : low x y x 1 = low x y x 0 := by
    rw [score_r] at h
    obtain ⟨p,q⟩ := seam x y x hx.le hy hx rfl
    exact le_antisymm (q.mpr h) p
  have win := (diagram x y x 0 1).mp (b.mpr (max_le le_rfl h))
  rw [ground_levels,zero_mul,add_zero,← e,he,abs_zero,zero_mul]
  refine ⟨?_,win,rfl,rfl⟩
  have mode := (seam_modes x y _ _ hx hy (sub_nonneg.mpr (low_zero_le_A x y x))
    (seam_scalar x y hx hy) (seam_cubic x y hx hy) 7).mpr (.inr ⟨.inr rfl,h⟩)
  rw [sub_sub_cancel] at mode
  exact ⟨⟨7,m⟩,rfl,by simp [mag,spin],mode⟩

/-- Both exceptional points on the half-line y ≥ 0, including the one
with all three couplings strictly positive. -/
theorem seam_score_zero (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    seamScore x y = 0 ↔ y = 0 ∨ y = x*(1+Real.sqrt 13)/2 := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)
  have rt : 1 < Real.sqrt 13 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have pos : 0 < 2*y-x+x*Real.sqrt 13 := by
    linarith only [hy,mul_lt_mul_of_pos_left rt hx]
  rw [seamScore,mul_eq_zero]
  apply or_congr_right
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp _).resolve_right pos.ne'
    linear_combination -2*h - (x^2/2)*sq
  · intro h
    rw [h]
    linear_combination -(x^2/4)*sq

theorem seam_five_iff (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    Module.finrank ℝ (space x y x (seamEnergy x y)) = 5 ↔
      y = 0 ∨ y = x*(1+Real.sqrt 13)/2 := by
  rw [seam_dimension x y hx hy,← seam_score_zero x y hx hy]
  split
  · rename_i lt
    exact iff_of_false (by decide) lt.ne
  split
  · rename_i e
    exact iff_of_true rfl e
  rename_i n
  exact iff_of_false (by decide) n

theorem seam_five (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y)
    (h : y = 0 ∨ y = x*(1+Real.sqrt 13)/2) :
    Module.finrank ℝ (space x y x (A x y x)) = 5 ∧
    PhysicalGround x y x 0 0 0 (A x y x) ∧
    ∀ m : Fin 3, PhysicalGround x y x 0 1 ((m.val : ℝ)-1) (A x y x) := by
  have score := (seam_score_zero x y hx hy).mpr h
  have eq := sub_eq_zero.mp ((seam_scalar x y hx hy).mpr score.ge)
  rw [seam_energy x y hx hy] at eq
  rw [eq]
  obtain ⟨g,p⟩ := seam_ground x y hx hy
  exact ⟨(seam_five_iff x y hx hy).mpr h,g,p.mpr score.le⟩

assert_kernel_only seam_score_zero
assert_kernel_only seam_five_iff
assert_kernel_only seam_five

/-- All five-dimensional singlet–triplet coexistence points at zero field
in the positive leg and intertriangle domain with nonnegative base exchange. -/
theorem five_coexistence (x y z : ℝ) (hx : 0 < x) (hy : 0 ≤ y) (hz : 0 < z) :
    (GroundSpin x y z 0 0 ∧ GroundSpin x y z 0 1 ∧
      Module.finrank ℝ (space x y z (low x y z 0)) = 5) ↔
    (y = peak x ∧ z = turn x) ∨
      (z = x ∧ (y = 0 ∨ y = x*(1+Real.sqrt 13)/2)) := by
  obtain ⟨a,b,_⟩ := zero_field x y z hx.le hy hz
  have tx : turn x < x := by linarith only [(turn_bounds x hx).2.2.1,hx]
  rw [a,b]
  rcases lt_trichotomy z x with lt|eq|gt
  · rw [test,if_neg (not_lt.mpr lt.le),if_neg lt.ne']
    constructor
    · rintro ⟨nonneg,nonpos,dim⟩
      have q := le_antisymm nonpos nonneg
      rw [(coincident x y z hy hz lt q).1,boundary_multiplicity x y z hz lt hy q] at dim
      by_contra n
      rw [if_neg (show ¬(y = peak x ∧ z = turn x) from fun h => n (.inl h))] at dim
      exact (by decide : (4 : ℕ) ≠ 5) dim
    rintro (⟨rfl,rfl⟩|⟨e,_⟩)
    · have q := at_peak x hx
      refine ⟨q.ge,q.le,?_⟩
      rw [(coincident _ _ _ hy hz lt q).1,boundary_multiplicity _ _ _ hz lt hy q,
        if_pos (And.intro rfl rfl)]
    exact (lt.ne e).elim
  · subst z
    rw [seam_energy x y hx hy,seam_five_iff x y hx hy,test,if_neg (lt_irrefl x),if_pos rfl,
      ← score_r]
    constructor
    · exact fun h => .inr ⟨rfl,h.2.2⟩
    rintro (⟨_,e⟩|⟨_,p⟩)
    · exact (tx.ne' e).elim
    exact ⟨le_max_left _ _,max_le le_rfl ((seam_score_zero x y hx hy).mpr p).le,p⟩
  rw [test,if_pos gt]
  exact iff_of_false (fun h => (by norm_num : ¬ (1 : ℝ) ≤ 0) h.2.1)
    (not_or.mpr ⟨fun h => (tx.trans gt).ne' h.2,fun h => gt.ne' h.1⟩)

assert_kernel_only five_coexistence
assert_kernel_only seam_scalar
assert_kernel_only seam_cubic
assert_kernel_only seam_energy
assert_kernel_only seam_dimension
assert_kernel_only seam_ground
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift
