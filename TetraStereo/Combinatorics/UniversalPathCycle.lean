import TetraStereo.Combinatorics.UniversalPlaneData

/-!
# Radius three fails even on an equilateral eight-cycle with tetrahedral angles

The six planar sites are shared by both placements. The two remaining
sites are opposite in the cycle. Reversing just one height preserves
every pair up to three bonds away. Every four consecutive sites contain
exactly one lifted site, hence make a nonflat tetrahedron.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Cycle
open HexagonStrip
noncomputable section

abbrev Label := Fin 8

def s : ℝ := Real.sqrt (1/2)
def a : ℝ := 3/2 - s
def b : ℝ := 1 + s
def h : ℝ := Real.sqrt (s-1/4)
def z (flip : Bool) := if flip then -h else h

def point (flip : Bool) : Label → V
  | 0 => !₂[a,0,h]
  | 1 => !₂[1,1,0]
  | 2 => !₂[0,b,0]
  | 3 => !₂[-1,1,0]
  | 4 => !₂[-a,0,z flip]
  | 5 => !₂[-1,-1,0]
  | 6 => !₂[0,-b,0]
  | 7 => !₂[1,-1,0]

theorem s_sq : s^2 = 1/2 := Real.sq_sqrt (by norm_num)

theorem s_bounds : 1/2 < s ∧ s < 3/4 := by
  have pos : 0 ≤ s := Real.sqrt_nonneg _
  constructor <;> nlinarith [s_sq]

theorem h_pos : 0 < h := Real.sqrt_pos.mpr (by linarith [s_bounds.1])

theorem h_sq : h^2 = s-1/4 := Real.sq_sqrt (by linarith [s_bounds.1])

variable (flip : Bool)

theorem z_sq : (z flip)^2 = s-1/4 := by
  cases flip <;> simp [z,h_sq]

private theorem xyz (p q : V) :
    ‖p-q‖^2 = (p 0-q 0)^2 + (p 1-q 1)^2 + (p 2-q 2)^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs]
  rfl

def D (i j : Label) := ‖point flip i - point flip j‖^2

theorem edge (i : Label) : D flip i (i+1) = 3/2 := by
  fin_cases i <;> rw [D, xyz] <;> norm_num [Fin.add_def,point,Matrix.cons_val_two,a,b]
    <;> linarith only [s_sq,h_sq,z_sq flip]

theorem angle (i : Label) : D flip i (i+2) = 4 := by
  fin_cases i <;> rw [D, xyz] <;> norm_num [Fin.add_def,point,Matrix.cons_val_two,a,b]
    <;> linarith only [s_sq,h_sq,z_sq flip]

def third (i : Label) := 3/2 + 4 * if i = 0 ∨ i = 1 ∨ i = 4 ∨ i = 5 then a else b

theorem torsion (i : Label) : D flip i (i+3) = third i := by
  fin_cases i <;> rw [D, xyz] <;> norm_num [Fin.add_def,Fin.ext_iff,point,Matrix.cons_val_two,third,a,b]
    <;> linarith only [s_sq,h_sq,z_sq flip]


theorem opposite (i : Label) : D flip i (i+4) =
    if i = 0 ∨ i = 4 then 4*a^2 + (h-z flip)^2 else
    if i = 2 ∨ i = 6 then 4*b^2 else 8 := by
  fin_cases i <;> rw [D, xyz] <;>
    norm_num [Fin.add_def,Fin.ext_iff,point,Matrix.cons_val_two] <;> ring

theorem changed : D false 0 4 < D true 0 4 := by
  have pos := sq_pos_of_pos h_pos
  change D false 0 (0+4) < D true 0 (0+4)
  rw [opposite,opposite]
  simp [z]
  linarith only [pos]

def volume (i : Label) :=
  det (point flip (i+1)-point flip i) (point flip (i+2)-point flip i)
    (point flip (i+3)-point flip i)

theorem volume_formula (i : Label) : volume flip i =
    ![-2*s*h, 2*s*z flip, -2*z flip, 2*z flip, -2*s*z flip, 2*s*h, -2*h, 2*h] i := by
  fin_cases i <;> norm_num [volume,det,Fin.add_def,point,Matrix.cons_val_two,a,b] <;> ring

theorem nonflat (i : Label) : volume flip i ≠ 0 := by
  have hs : s ≠ 0 := by linarith [s_bounds.1]
  have hz : z flip ≠ 0 := by cases flip <;> simp [z,h_pos.ne']
  rw [volume_formula]
  fin_cases i <;> norm_num [Matrix.cons_val_two,hs,h_pos.ne',hz]


theorem through_three (i j : Label) (short : i.val ≤ j.val + 3 ∧ j.val ≤ i.val + 3 ∨
    i.val + 5 ≤ j.val ∨ j.val + 5 ≤ i.val) : D false i j = D true i j := by
  have cases8 : ∀ x y : Label, (x.val ≤ y.val + 3 ∧ y.val ≤ x.val + 3 ∨
      x.val + 5 ≤ y.val ∨ y.val + 5 ≤ x.val) →
      x = y ∨ y = x+1 ∨ y = x+2 ∨ y = x+3 ∨ x = y+1 ∨ x = y+2 ∨ x = y+3 := by
    decide +kernel
  have rev (v : Bool) (x y : Label) : D v x y = D v y x := by rw [D, D, norm_sub_rev]
  rcases cases8 i j short with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp [D]
  · rw [edge,edge]
  · rw [angle,angle]
  · rw [torsion,torsion]
  · rw [rev false,rev true,edge,edge]
  · rw [rev false,rev true,angle,angle]
  rw [rev false,rev true,torsion,torsion]

theorem diameter_lower (i : Label) : 3/2 < D flip i (i+4) := by
  rw [opposite]
  have ha : 3/4 < a := by unfold a; linarith [s_bounds.2]
  have hb : 1 < b := by unfold b; linarith [s_bounds.1]
  split
  · nlinarith only [ha,sq_nonneg (h-z flip)]
  split
  · nlinarith only [hb]
  norm_num

theorem lower (i j : Label) (ne : i ≠ j) : 3/2 ≤ D flip i j := by
  have cases8 : ∀ x y : Label, x ≠ y →
      y = x+1 ∨ y = x+2 ∨ y = x+3 ∨ y = x+4 ∨ x = y+1 ∨ x = y+2 ∨ x = y+3 := by
    decide +kernel
  have rev (x y : Label) : D flip x y = D flip y x := by rw [D, D, norm_sub_rev]
  have far (x : Label) : 3/2 ≤ third x := by
    unfold third
    split <;> simp only [a,b] <;> linarith [s_bounds.1,s_bounds.2]
  rcases cases8 i j ne with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [edge]
  · rw [angle]; norm_num
  · rw [torsion]; exact far _
  · exact (diameter_lower flip _).le
  · rw [rev,edge]
  · rw [rev,angle]; norm_num
  rw [rev,torsion]
  exact far _

theorem injective : Function.Injective (point flip) := by
  intro i j eq
  by_contra ne
  have h := lower flip i j ne
  rw [D, eq,sub_self,norm_zero] at h
  norm_num at h

open scoped InnerProductSpace

private theorem average (p q v : V) (t : ℝ) :
    ‖p + t • (q-p) - v‖^2 =
      (1-t)*‖p-v‖^2 + t*‖q-v‖^2 - t*(1-t)*‖p-q‖^2 := by
  simp only [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,
    inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm q p,real_inner_comm v p,real_inner_comm v q]
  ring

private theorem keep_away {p q v : V} {t l : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (edgeSq : ‖p-q‖^2 = 3/2) (f : l ≤ ‖p-v‖^2) (g : l ≤ ‖q-v‖^2) :
    l-3/8 ≤ ‖p+t • (q-p)-v‖^2 := by
  rw [average, edgeSq]
  linarith only [mul_le_mul_of_nonneg_left f (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left g ht.1,sq_nonneg (t-1/2)]

theorem disjoint (i j : Label) (d : i ≠ j) (e : i ≠ j+1) (f : i+1 ≠ j) :
    Separated (point flip i) (point flip (i+1)) (point flip j) (point flip (j+1)) := by
  intro t u ht hu same
  have bc (k : Label) (n : k ≠ j) (m : k ≠ j+1) :
      3/2-3/8 ≤ ‖point flip k-(point flip j+u • (point flip (j+1)-point flip j))‖^2 := by
    rw [norm_sub_rev]
    exact keep_away hu (edge flip _) (lower flip _ _ n.symm) (lower flip _ _ m.symm)
  have good := keep_away ht (edge flip i) (bc i d e)
    (bc (i+1) f (fun h => d (add_right_cancel h)))
  rw [same,sub_self,norm_zero] at good
  norm_num at good

theorem tetrahedral (i : Label) :
    Bend (.exactly (-1/3)) (point flip i - point flip (i+1))
      (point flip (i+2) - point flip (i+1)) := by
  have ab := edge flip i
  have bc := edge flip (i+1)
  have ac := angle flip i
  unfold D at ab bc ac
  rw [show i+1+1=i+2 by rw [add_assoc]; rfl,norm_sub_rev] at bc
  have same := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (ab.trans bc.symm)
  have eq := norm_sub_sq_real (point flip i-point flip (i+1))
    (point flip (i+2)-point flip (i+1))
  rw [sub_sub_sub_cancel_right,ab,bc,ac] at eq
  rw [Bend, Band.exactly_iff,same,← sq,bc]
  norm_num
  linarith

theorem changed_iff (i j : Label) :
    D false i j ≠ D true i j ↔ (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) := by
  constructor
  · intro ne
    have far : ∀ x y : Label,
        ¬ (x.val ≤ y.val + 3 ∧ y.val ≤ x.val + 3 ∨
          x.val + 5 ≤ y.val ∨ y.val + 5 ≤ x.val) → y = x+4 := by decide +kernel
    obtain rfl := far i j (mt (through_three i j) ne)
    rw [opposite,opposite] at ne
    by_cases e : i = 0 ∨ i = 4
    · rcases e with rfl | rfl <;> decide
    simp [e] at ne
  rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact changed.ne
  rw [D,D,norm_sub_rev,norm_sub_rev (point true 4)]
  exact changed.ne

assert_kernel_only tetrahedral
assert_kernel_only changed_iff
assert_kernel_only edge
assert_kernel_only angle
assert_kernel_only torsion
assert_kernel_only through_three
assert_kernel_only opposite
assert_kernel_only changed
assert_kernel_only nonflat
assert_kernel_only lower
assert_kernel_only injective
assert_kernel_only disjoint

end
end TetraStereo.Combinatorics.UniversalStereo.Path.Cycle
