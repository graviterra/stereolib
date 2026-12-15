import TetraStereo.Combinatorics.UniversalAtlasSenseRigid

/-!
# What the fourth row records

Fix a triangle of positive squared parallelogram area. Its three rows of
squared distances determine the squared oriented volume at every label.
A point outside the plane provides a sign reference. Relative signs with
respect to it determine all products of oriented volumes and hence every
remaining squared distance. If the whole configuration is planar, no
reference or sign is needed. Both assertions allow coincident labels.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas.Height
open HexagonStrip HexagonCage
open scoped InnerProductSpace

noncomputable section

variable {I : Type} {a b c r : I} {p q : I → V}

def table (p : I → V) (i j : I) := ‖p i-p j‖^2

def Rows (a b c : I) (p q : I → V) :=
  ∀ x ∈ [a,b,c], ∀ i, table p x i = table q x i

def gram (p : I → V) (a i j : I) : ℝ := ⟪p i-p a,p j-p a⟫_ℝ

def area (p : I → V) (a b c : I) : ℝ :=
  gram p a b b * gram p a c c - gram p a b c * gram p a c b

def vol (p : I → V) (a b c i : I) := volumeAt a p b c i

def side (p : I → V) (a b c r i : I) := decide (0 < vol p a b c r * vol p a b c i)

theorem polar (p : I → V) (a i j : I) :
    table p i j = table p a i + table p a j - 2*gram p a i j := by
  have h := norm_sub_sq_real (p i-p a) (p j-p a)
  rw [sub_sub_sub_cancel_right,norm_sub_rev (p i) (p a),norm_sub_rev (p j) (p a)] at h
  unfold table gram
  linarith only [h]

theorem Rows.gram_eq (h : Rows a b c p q) (i j : I) (hi : i ∈ [a,b,c]) :
    gram p a i j = gram q a i j := by
  have eq := h i hi j
  rw [polar p a,polar q a,h a List.mem_cons_self,h a List.mem_cons_self] at eq
  linarith only [eq]

theorem Rows.symm (h : Rows a b c p q) : Rows a b c q p :=
  fun i hi j => (h i hi j).symm

theorem Rows.trans {s : I → V} (h : Rows a b c p q) (g : Rows a b c q s) :
    Rows a b c p s := fun i hi j => (h i hi j).trans (g i hi j)

theorem Rows.area_eq (h : Rows a b c p q) : area p a b c = area q a b c := by
  unfold area
  simp only [fun j => h.gram_eq b j (by simp),fun j => h.gram_eq c j (by simp)]

/-- The product changes affinely with the one unknown squared distance.
The coefficient is minus half the squared area of the parallelogram. -/
theorem Rows.delta (h : Rows a b c p q) (i j : I) :
    2*(vol p a b c i * vol p a b c j - vol q a b c i * vol q a b c j) =
      area p a b c * (table q i j - table p i j) := by
  have mixed (v : I → V) :
      vol v a b c i * vol v a b c j =
        gram v a b b * (gram v a c c * gram v a i j - gram v a c j * gram v a c i) -
        gram v a b c * (gram v a c b * gram v a i j - gram v a c j * gram v a b i) +
        gram v a b j * (gram v a c b * gram v a c i - gram v a c c * gram v a b i) := by
    unfold vol volumeAt gram
    rw [HexagonOrbit.mixed_gram,real_inner_comm (v i-v a) (v c-v a),
      real_inner_comm (v i-v a) (v b-v a)]
  rw [mixed,mixed,polar q a,polar p a,h a List.mem_cons_self,h a List.mem_cons_self]
  simp only [area,fun t => h.gram_eq b t (by simp),fun t => h.gram_eq c t (by simp)]
  ring

theorem Rows.squared (h : Rows a b c p q) (i : I) :
    vol p a b c i ^ 2 = vol q a b c i ^ 2 := by
  have e := h.delta i i
  simp only [table,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at e
  linarith only [e]

theorem Rows.entry (h : Rows a b c p q) (pos : 0 < area p a b c) (i j : I)
    (eq : vol p a b c i * vol p a b c j = vol q a b c i * vol q a b c j) :
    table p i j = table q i j := by
  have e := h.delta i j
  rw [eq,sub_self,mul_zero] at e
  exact (sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left pos.ne')).symm

theorem identified (h : Rows a b c p q) (pos : 0 < area p a b c)
    (ref : vol p a b c r ≠ 0) (signs : ∀ i, side p a b c r i = side q a b c r i) :
    table p = table q := by
  have paired (i : I) : vol p a b c r * vol p a b c i = vol q a b c r * vol q a b c i :=
    HexagonOrbit.same_of_sign (by rw [mul_pow,mul_pow,h.squared,h.squared]) (signs i)
  funext i j
  apply h.entry pos
  apply mul_left_cancel₀ (pow_ne_zero 2 ref)
  calc
    _ = (vol p a b c r * vol p a b c i) * (vol p a b c r * vol p a b c j) := by ring
    _ = _ := by rw [paired,paired,h.squared r]; ring

theorem planar (h : Rows a b c p q) (pos : 0 < area p a b c)
    (flat : ∀ i, vol p a b c i = 0) : table p = table q := by
  funext i j
  apply h.entry pos
  have z : vol q a b c i = 0 := by
    apply sq_eq_zero_iff.mp
    rw [← h.squared,flat]
    norm_num
  rw [flat,z,zero_mul,zero_mul]

/-- The reference itself and all planar points need no bits. -/
theorem identified_nonflat (h : Rows a b c p q) (pos : 0 < area p a b c)
    (ref : vol p a b c r ≠ 0)
    (signs : ∀ i, i ≠ r → vol p a b c i ≠ 0 → side p a b c r i = side q a b c r i) :
    table p = table q := by
  apply identified h pos ref
  intro i
  by_cases e : i = r
  · subst i
    simp only [side,← sq,h.squared]
  by_cases flat : vol p a b c i = 0
  · have z : vol q a b c i = 0 := by
      apply sq_eq_zero_iff.mp
      rw [← h.squared,flat]
      norm_num
    simp [side,flat,z]
  exact signs i e flat

assert_kernel_only Rows.delta
assert_kernel_only Rows.squared
assert_kernel_only identified
assert_kernel_only planar
assert_kernel_only identified_nonflat

end
end TetraStereo.Combinatorics.UniversalStereo.Atlas.Height
