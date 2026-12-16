import TetraStereo.Combinatorics.UniversalMolDirectionGeometry

/-!
# Exact elimination of one ideal trigonal alkene

Read the three successive bond directions as u, d, v along the
traversal. The outward ring carriers are −u and v. At equal nondegenerate
bond angles, E transmits u unchanged and Z reflects it about d. At 120°
the reflection is exactly d−u. Positive physical bond lengths are
independent of this directional calculation.

The two additional unit directions at ideal trigonal centers are forced.
Their construction satisfies all four carrier readings at the same time.
No assertion about strain, interatomic clearance or chemical stability
is made by this local elimination.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolIdeal
open HexagonStrip
open scoped InnerProductSpace

def UnitDir (u : V) := ⟪u,u⟫_ℝ = 1

def Frame (g : Geometry) (u d v : V) :=
  UnitDir u ∧ UnitDir d ∧ UnitDir v ∧ ⟪u,d⟫_ℝ = 1/2 ∧ ⟪d,v⟫_ℝ = 1/2 ∧ Alkene g d (-u) v

private theorem cp_scale (a b : ℝ) (d l : V) : cp (a • d) (b • l) = (a*b) • cp d l := by
  ext i
  fin_cases i <;> simp [cp] <;> ring

/-- Passage between the unit-direction reading and three independently
scaled bond vectors. -/
theorem alkene_scale (g : Geometry) (d l r : V) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Alkene g (a • d) (b • l) (c • r) ↔ Alkene g d l r := by
  have e : det (a • d) (b • l) (c • r) = (a*b*c)*det d l r := by
    simp [det]
    ring
  have sign (s : Sense) (k t : ℝ) (hk : 0 < k) : s.accepts (k*t) ↔ s.accepts t := by
    cases s
    · exact mul_pos_iff_of_pos_left hk
    exact ⟨fun h => lt_of_not_ge fun hn => not_lt_of_ge (mul_nonneg hk.le hn) h,
      fun h => mul_neg_of_pos_of_neg hk h⟩
  rw [alkene_iff,alkene_iff,e,cp_scale,cp_scale,real_inner_smul_left,real_inner_smul_right,
    sign _ _ _ (mul_pos ha hb),sign _ _ _ (mul_pos ha hc)]
  simp [ha.ne',hb.ne',hc.ne']

theorem four_scale (g : Geometry) (d l h r k : V) {a b c e f : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) (hf : 0 < f) :
    MolDirection.Four g (a • d) (b • l) (c • h) (e • r) (f • k) ↔
      MolDirection.Four g d l h r k := by
  rw [MolDirection.Four,MolDirection.Four,alkene_scale _ _ _ _ ha hb he,
    alkene_scale _ _ _ _ ha hb hf,alkene_scale _ _ _ _ ha hc he,alkene_scale _ _ _ _ ha hc hf]

private theorem normal_sq {d a : V} {c : ℝ} (hd : UnitDir d) (ha : UnitDir a)
    (h : ⟪d,a⟫_ℝ = c) : ‖cp d a‖^2 = 1 - c^2 := by
  have t := cp_norm d a
  rw [← real_inner_self_eq_norm_sq d,← real_inner_self_eq_norm_sq a,h,hd,ha] at t
  linarith

private theorem recover {d a b : V} (hd : UnitDir d) (same : ⟪d,a⟫_ℝ = ⟪d,b⟫_ℝ)
    (cross : cp d a = cp d b) : a = b := by
  have h := congrArg (cp d) cross
  rw [triple_cp,triple_cp,hd,one_smul,one_smul,same] at h
  exact sub_right_injective h

private theorem cp_reflect (d u : V) (t : ℝ) : cp d (t • d - u) = cp d (-u) := by
  ext i
  fin_cases i <;> simp [cp] <;> ring

private theorem cp_flip (d u : V) : cp d (-u) = -cp d u := by
  ext i
  fin_cases i <;> simp [cp] <;> ring

/-- The equal-angle result holds for every common forward cosine c
with |c| < 1. The E/Z labels here refer to the selected ring carriers. -/
theorem equal_angle (g : Geometry) {u d v : V} {c : ℝ} (hc : c^2 < 1)
    (hu : UnitDir u) (hd : UnitDir d) (hv : UnitDir v)
    (left : ⟪u,d⟫_ℝ = c) (right : ⟪d,v⟫_ℝ = c) :
    Alkene g d (-u) v ↔ v = if g = .E then u else (2*c) • d - u := by
  have du : ⟪d,u⟫_ℝ = c := by rw [real_inner_comm,left]
  have a : ‖cp d (-u)‖^2 = 1-c^2 := by rw [cp_flip,norm_neg,normal_sq hd hu du]
  have b := normal_sq hd hv right
  have ne : cp d (-u) ≠ 0 := by
    intro z
    rw [z,norm_zero] at a
    linarith
  constructor
  · rintro ⟨_,t,e,h⟩
    have eq := congrArg (fun w : V => ‖w‖^2) e
    simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,a,b] at eq
    have sq : t^2 = 1 := mul_right_cancel₀ (sub_pos.mpr hc).ne' (by linarith)
    cases g
    · change 0 < t at h
      have t1 : t = 1 := by nlinarith
      rw [t1,one_smul] at e
      rw [if_neg (by decide : Geometry.Z ≠ Geometry.E)]
      apply recover hd
      · rw [right,inner_sub_right,real_inner_smul_right,hd,du]
        ring
      rw [e,cp_reflect]
    change t < 0 at h
    have t1 : t = -1 := by nlinarith
    rw [t1,neg_one_smul,cp_flip,neg_neg] at e
    rw [if_pos rfl]
    exact recover hd (right.trans du.symm) e
  intro eq
  rw [eq]
  cases g
  · rw [if_neg (by decide : Geometry.Z ≠ Geometry.E)]
    exact ⟨ne,1,by rw [cp_reflect,one_smul],show (0:ℝ) < 1 from one_pos⟩
  rw [if_pos rfl]
  exact ⟨ne,-1,by rw [neg_one_smul,cp_flip,neg_neg],show (-1:ℝ) < 0 by norm_num⟩

theorem frameE (u d v : V) :
    Frame .E u d v ↔ UnitDir u ∧ UnitDir d ∧ ⟪u,d⟫_ℝ = 1/2 ∧ v = u := by
  constructor
  · rintro ⟨a,b,c,l,r,h⟩
    exact ⟨a,b,l,(equal_angle .E (by norm_num) a b c l r).mp h⟩
  rintro ⟨a,b,l,e⟩
  subst v
  have r : ⟪d,u⟫_ℝ = 1/2 := by rw [real_inner_comm,l]
  exact ⟨a,b,a,l,r,(equal_angle .E (by norm_num) a b a l r).mpr rfl⟩

theorem frameZ (u d v : V) :
    Frame .Z u d v ↔ UnitDir u ∧ UnitDir v ∧ ⟪u,v⟫_ℝ = -(1/2) ∧ d = u+v := by
  constructor
  · rintro ⟨a,b,c,l,r,h⟩
    have eq := (equal_angle .Z (by norm_num) a b c l r).mp h
    norm_num [show Geometry.Z ≠ Geometry.E by decide] at eq
    refine ⟨a,c,?_,?_⟩
    · rw [eq,inner_sub_right,l,a]
      norm_num
    rw [eq,add_sub_cancel]
  rintro ⟨a,c,dot,rfl⟩
  have l : ⟪u,u+v⟫_ℝ = 1/2 := by rw [inner_add_right,a,dot]; norm_num
  have r : ⟪u+v,v⟫_ℝ = 1/2 := by rw [inner_add_left,c,dot]; norm_num
  have b : UnitDir (u+v) := by
    unfold UnitDir
    rw [inner_add_left,l,real_inner_comm (u+v) v,r]
    norm_num
  refine ⟨a,b,c,l,r,(equal_angle .Z (by norm_num) a b c l r).mpr ?_⟩
  norm_num [show Geometry.Z ≠ Geometry.E by decide]

def Trigonal (a b h : V) :=
  UnitDir a ∧ UnitDir b ∧ UnitDir h ∧ ⟪a,b⟫_ℝ = -(1/2) ∧
    ⟪a,h⟫_ℝ = -(1/2) ∧ ⟪b,h⟫_ℝ = -(1/2)

/-- All three pairwise 120° tests force the third direction uniquely,
without a separate planarity hypothesis. -/
theorem trigonal_iff (a b h : V) :
    Trigonal a b h ↔ UnitDir a ∧ UnitDir b ∧ ⟪a,b⟫_ℝ = -(1/2) ∧ h = -(a+b) := by
  constructor
  · rintro ⟨u,v,w,p,q,r⟩
    refine ⟨u,v,p,?_⟩
    unfold UnitDir at u v w
    apply eq_neg_of_add_eq_zero_left
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simp only [inner_add_left,inner_add_right,u,v,w,p,q,r,real_inner_comm a b,
      real_inner_comm a h,real_inner_comm b h]
    norm_num
  rintro ⟨u,v,p,rfl⟩
  unfold UnitDir at u v
  refine ⟨u,v,?_,p,?_,?_⟩ <;>
    simp only [UnitDir,inner_add_left,inner_add_right,inner_neg_left,inner_neg_right,
      u,v,p,real_inner_comm a b] <;> norm_num

variable {g : Geometry} {u d v : V}

theorem Frame.four (h : Frame g u d v) :
    MolDirection.Four g d (-u) (u-d) v (d-v) := by
  have t := h.2.2.2.2.2
  rw [MolDirection.four_iff]
  refine ⟨t,⟨t.1,-1,?_,show (-1:ℝ) < 0 by norm_num⟩,
    ⟨t.nondegenerate.2.2,-1,?_,show (-1:ℝ) < 0 by norm_num⟩⟩
  all_goals ext i; fin_cases i <;> simp [cp] <;> ring

/-- Exact elimination of both additional unit ligands, retaining the
four coupled carrier readings. -/
theorem hydrogen_iff (g : Geometry) (u d v a b : V) :
    Trigonal (-u) d a ∧ Trigonal (-d) v b ∧ MolDirection.Four g d (-u) a v b ↔
      Frame g u d v ∧ a = u-d ∧ b = d-v := by
  have left : Trigonal (-u) d a ↔
      UnitDir u ∧ UnitDir d ∧ ⟪u,d⟫_ℝ = 1/2 ∧ a = u-d := by
    rw [trigonal_iff]
    simp [UnitDir,inner_neg_left,sub_eq_add_neg,add_comm]
  have right : Trigonal (-d) v b ↔
      UnitDir d ∧ UnitDir v ∧ ⟪d,v⟫_ℝ = 1/2 ∧ b = d-v := by
    rw [trigonal_iff]
    simp [UnitDir,inner_neg_left,sub_eq_add_neg,add_comm]
  rw [left,right]
  constructor
  · rintro ⟨⟨a1,b1,l,e⟩,⟨_,c1,r,f⟩,h⟩
    exact ⟨⟨a1,b1,c1,l,r,h.1⟩,e,f⟩
  rintro ⟨h,rfl,rfl⟩
  have four := h.four
  obtain ⟨hu,hd,hv,l,r,_⟩ := h
  exact ⟨⟨hu,hd,l,rfl⟩,⟨hd,hv,r,rfl⟩,four⟩

assert_kernel_only alkene_scale
assert_kernel_only four_scale
assert_kernel_only equal_angle
assert_kernel_only frameE
assert_kernel_only frameZ
assert_kernel_only trigonal_iff
assert_kernel_only Frame.four
assert_kernel_only hydrogen_iff
end TetraStereo.Combinatorics.UniversalStereo.MolIdeal
