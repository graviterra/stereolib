import TetraStereo.Combinatorics.UniversalMolIdealDistanceMirror

/-!
# A three-point frame for the whole reflected configuration

The three anchors need only be noncollinear. Every other position is
specified by the three squared distances to the anchors and one signed
volume, including points in the plane of the anchors.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror
open HexagonStrip MolIdeal
open scoped InnerProductSpace

def Good (a b c : V) : Prop :=
  ‖b-a‖^2 * ‖c-a‖^2 - ⟪b-a,c-a⟫_ℝ^2 ≠ 0

def Triangle (a b c A B C : V) : Prop :=
  ‖a-b‖^2 = ‖A-B‖^2 ∧ ‖a-c‖^2 = ‖A-C‖^2 ∧ ‖b-c‖^2 = ‖B-C‖^2

def Reads (a b c A B C x y : V) : Prop :=
  ‖x-a‖^2 = ‖y-A‖^2 ∧ ‖x-b‖^2 = ‖y-B‖^2 ∧ ‖x-c‖^2 = ‖y-C‖^2 ∧
    Three.vol A B C y = -Three.vol a b c x

variable {a b c A B C x y : V} {g : V → V}

private theorem anchor (a b c x : V) : Three.vol a b c x = det (b-a) (c-a) (x-a) := by
  simp [Three.vol,det]
  ring

theorem good_of_vol (h : Three.vol a b c x ≠ 0) : Good a b c := by
  have eq : ⟪cp (b-a) (c-a),x-a⟫_ℝ = det (b-a) (c-a) (x-a) := by
    generalize b-a = u
    generalize c-a = v
    generalize x-a = w
    simp [cp,det,PiLp.inner_apply,Fin.sum_univ_succ]
    ring
  rw [anchor,← eq] at h
  rw [Good,← cp_norm,add_sub_cancel_right]
  intro zero
  have e := norm_eq_zero.mp (sq_eq_zero_iff.mp zero)
  rw [e,inner_zero_left] at h
  exact h rfl

private theorem gram (ab : ‖a-b‖^2 = ‖A-B‖^2) (ac : ‖a-c‖^2 = ‖A-C‖^2)
    (bc : ‖b-c‖^2 = ‖B-C‖^2) : ⟪b-a,c-a⟫_ℝ = ⟪B-A,C-A⟫_ℝ := by
  have e : ‖(b-a)-(c-a)‖^2 = ‖(B-A)-(C-A)‖^2 := by
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,bc]
  rw [norm_sub_sq_real,norm_sub_sq_real (B-A) (C-A),norm_sub_rev b a,norm_sub_rev c a,
    norm_sub_rev B A,norm_sub_rev C A,ab,ac] at e
  linarith only [e]

theorem Triangle.good (t : Triangle a b c A B C) (h : Good a b c) : Good A B C := by
  rw [Good,norm_sub_rev b a,norm_sub_rev c a,t.1,t.2.1,gram t.1 t.2.1 t.2.2,
    norm_sub_rev A B,norm_sub_rev A C] at h
  exact h

private theorem distance (iso : Michel.improper g) (a b : V) :
    ‖a-b‖^2 = ‖g a-g b‖^2 := by
  rw [← dist_eq_norm,← dist_eq_norm,iso.1.dist_eq]

theorem triangle_of_improper (iso : Michel.improper g) (ga : g a = A)
    (gb : g b = B) (gc : g c = C) : Triangle a b c A B C := by
  subst A B C
  exact ⟨distance iso ..,distance iso ..,distance iso ..⟩

theorem reads_of_improper (iso : Michel.improper g) (ga : g a = A)
    (gb : g b = B) (gc : g c = C) (gx : g x = y) : Reads a b c A B C x y := by
  subst A B C y
  exact ⟨distance iso ..,distance iso ..,distance iso ..,iso.2 ..⟩

theorem Triangle.place (t : Triangle a b c A B C) :
    ∃ g, Michel.improper g ∧ g a = A ∧ g b = B ∧ g c = C := by
  let p : Fin 3 → V := ![a,b,c]
  let q : Fin 3 → V := ![A,B,C]
  have dist : ∀ i j, ‖p i-p j‖^2 = ‖q i-q j‖^2 := by
    have rev {x y X Y : V} (e : ‖x-y‖^2 = ‖X-Y‖^2) : ‖y-x‖^2 = ‖Y-X‖^2 := by
      rwa [norm_sub_rev y x,norm_sub_rev Y X]
    intro i j
    fin_cases i <;> fin_cases j <;> first
      | exact t.1
      | exact t.2.1
      | exact t.2.2
      | exact rev t.1
      | exact rev t.2.1
      | exact rev t.2.2
      | simp
  have flat : ∀ i j k, volumeAt 0 p i j k = 0 := by
    have pigeon : ∀ i j k : Fin 3, i = 0 ∨ j = 0 ∨ k = 0 ∨ i = j ∨ i = k ∨ j = k := by decide
    intro i j k
    rcases pigeon i j k with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [volumeAt,det] <;> ring
  obtain ⟨g,iso,m⟩ := (distance_mirror_iff 0 p q).mpr ⟨dist,.inl flat⟩
  exact ⟨g,iso,m 0,m 1,m 2⟩

/-- Two planar projections and one oriented height. With fixed anchors
these are three affine scalar measurements of each test point. -/
def AffineReads (a b c A B C x y : V) : Prop :=
  ⟪x-a,b-a⟫_ℝ = ⟪y-A,B-A⟫_ℝ ∧ ⟪x-a,c-a⟫_ℝ = ⟪y-A,C-A⟫_ℝ ∧
    Three.vol A B C y = -Three.vol a b c x

theorem Reads.affine (t : Triangle a b c A B C) (h : Reads a b c A B C x y) :
    AffineReads a b c A B C x y := by
  have d := h.1
  rw [norm_sub_rev x a,norm_sub_rev y A] at d
  exact ⟨gram d t.1 h.2.1,gram d t.2.1 h.2.2.1,h.2.2.2⟩

private theorem locate {u v : V} (h : Good a b c)
    (l : ⟪u-a,b-a⟫_ℝ = ⟪v-a,b-a⟫_ℝ) (r : ⟪u-a,c-a⟫_ℝ = ⟪v-a,c-a⟫_ℝ)
    (e : Three.vol a b c u = Three.vol a b c v) : u = v := by
  have perp (w : V) (k : ⟪u-a,w-a⟫_ℝ = ⟪v-a,w-a⟫_ℝ) : ⟪w-a,u-v⟫_ℝ = 0 := by
    rw [real_inner_comm,← sub_sub_sub_cancel_right u v a,inner_sub_left,k,sub_self]
  have z : det (b-a) (c-a) (u-v) = 0 := by
    rw [anchor,anchor] at e
    rw [← sub_sub_sub_cancel_right u v a]
    have sub (x y z w : V) : det x y (z-w) = det x y z - det x y w := by simp [det]; ring
    rw [sub,e,sub_self]
  have m := HexagonOrbit.mixed_gram (b-a) (c-a) (u-v) (b-a) (c-a) (u-v)
  rw [z,perp b l,perp c r,real_inner_comm (b-a) (c-a),real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at m
  have zero : (‖b-a‖^2 * ‖c-a‖^2 - ⟪b-a,c-a⟫_ℝ^2) * ‖u-v‖^2 = 0 := by linarith only [m]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp zero).resolve_left h)))

theorem reads_affine_iff (h : Good a b c) (t : Triangle a b c A B C) :
    Reads a b c A B C x y ↔ AffineReads a b c A B C x y := by
  refine ⟨Reads.affine t,fun r => ?_⟩
  obtain ⟨g,iso,ga,gb,gc⟩ := t.place
  have z := (reads_of_improper iso ga gb gc (rfl : g x = g x)).affine t
  exact reads_of_improper iso ga gb gc (locate (t.good h) (z.1.symm.trans r.1)
    (z.2.1.symm.trans r.2.1) (z.2.2.trans r.2.2.symm))

theorem register (h : Good a b c) (t : Triangle a b c A B C) :
    ∃ g, Michel.improper g ∧ ∀ x y, Reads a b c A B C x y ↔ g x = y := by
  obtain ⟨g,iso,ga,gb,gc⟩ := t.place
  refine ⟨g,iso,fun x y => ⟨?_,reads_of_improper iso ga gb gc⟩⟩
  intro d
  have z := (reads_of_improper iso ga gb gc (rfl : g x = g x)).affine t
  have r := d.affine t
  exact locate (t.good h) (z.1.symm.trans r.1)
    (z.2.1.symm.trans r.2.1) (z.2.2.trans r.2.2.symm)

theorem register_unique (h : Good a b c) (t : Triangle a b c A B C) :
    ∃! g, Michel.improper g ∧ g a = A ∧ g b = B ∧ g c = C := by
  obtain ⟨f,iso,fa,fb,fc⟩ := t.place
  obtain ⟨g,_,e⟩ := register h t
  refine ⟨f,⟨iso,fa,fb,fc⟩,?_⟩
  rintro k ⟨im,ka,kb,kc⟩
  funext x
  exact ((e x (k x)).mp (reads_of_improper im ka kb kc rfl)).symm.trans
    ((e x (f x)).mp (reads_of_improper iso fa fb fc rfl))

/-- With the distances available, only the side of the plane matters.
A zero height on either side forces both points to be coplanar. -/
theorem reads_sign_iff (t : Triangle a b c A B C) :
    Reads a b c A B C x y ↔
      ‖x-a‖^2 = ‖y-A‖^2 ∧ ‖x-b‖^2 = ‖y-B‖^2 ∧ ‖x-c‖^2 = ‖y-C‖^2 ∧
        Three.vol a b c x * Three.vol A B C y ≤ 0 := by
  constructor
  · rintro ⟨d,l,r,e⟩
    refine ⟨d,l,r,?_⟩
    rw [e,mul_neg]
    exact neg_nonpos.mpr (mul_self_nonneg _)
  rintro ⟨d,l,r,sign⟩
  refine ⟨d,l,r,?_⟩
  have sqr : (Three.vol a b c x)^2 = (Three.vol A B C y)^2 := by
    have d' := d
    rw [norm_sub_rev x a,norm_sub_rev y A] at d'
    rw [anchor,anchor,sq,sq,HexagonOrbit.mixed_gram,HexagonOrbit.mixed_gram]
    rw [real_inner_comm (b-a) (c-a),real_inner_comm (x-a) (c-a),real_inner_comm (x-a) (b-a),
        real_inner_comm (B-A) (C-A),real_inner_comm (y-A) (C-A),real_inner_comm (y-A) (B-A)]
    simp only [real_inner_self_eq_norm_sq,norm_sub_rev B A,norm_sub_rev C A,
      norm_sub_rev b a,norm_sub_rev c a,t.1,t.2.1,d,gram t.1 t.2.1 t.2.2,
      gram d' t.1 l,gram d' t.2.1 r]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sqr.symm with eq|eq
  · rw [eq] at sign ⊢
    nlinarith
  exact eq

assert_kernel_only good_of_vol
assert_kernel_only Triangle.good
assert_kernel_only triangle_of_improper
assert_kernel_only reads_of_improper
assert_kernel_only Triangle.place
assert_kernel_only Reads.affine
assert_kernel_only reads_affine_iff
assert_kernel_only register
assert_kernel_only register_unique
assert_kernel_only reads_sign_iff
end TetraStereo.Combinatorics.UniversalStereo.MolMirror
