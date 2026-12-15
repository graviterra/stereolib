import TetraStereo.Combinatorics.UniversalContactNestedRoots

/-!
# Two uniform squared-distance bands distinguish the signs of any fan

Choose all squared tip parameters in [3/4,1]. For the entire sweep
1 ≤ s ≤ 2, equal signs give squared distance at most 1/4, whereas
opposite signs give squared distance at least 3/2. Consequently the
same two rational bands [0,1/2] and [1,4] work for all contacts, with
slack on the distinguishing thresholds independent of the fan size.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Encoding

open Set

def lo (equal : Bool) : ℚ := if equal then 0 else 1
def hi (equal : Bool) : ℚ := if equal then 1/2 else 4

variable {s a b : ℝ}

theorem gap (ha : a ∈ Icc (3/4:ℝ) 1) (hb : b ∈ Icc (3/4:ℝ) 1)
    (hs : s ∈ Icc (1:ℝ) 2) :
    branch 2 a b true s ∈ Icc (0:ℝ) (1/4) ∧
    branch 2 a b false s ∈ Icc (3/2:ℝ) 4 := by
  have pa : 0 < a := by linarith only [ha.1]
  have pb : 0 < b := by linarith only [hb.1]
  have ht : (2:ℝ) < 4 := by norm_num
  have ca : 2 ≤ 4-a := by linarith only [ha.2]
  have cb : 2 ≤ 4-b := by linarith only [hb.2]
  have nn := branch_nonneg pa pb ht ca cb hs.2 true
  have small : |a-b| ≤ 1/4 := by
    rw [abs_le]
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]
  refine ⟨⟨nn,(branch_bounds pa pb ht ca cb hs.2).1.trans small⟩,?_,?_⟩
  · have ra : a ≤ 4-s-a := by linarith only [ha.2,hs.2]
    have rb : b ≤ 4-s-b := by linarith only [hb.2,hs.2]
    have rad : 2*a*b ≤ Real.sqrt (4*a*b*(4-s-a)*(4-s-b)) := by
      apply Real.le_sqrt_of_sq_le
      have product := mul_le_mul ra rb pb.le (pa.le.trans ra)
      linarith only [mul_le_mul_of_nonneg_left product (show 0 ≤ 4*a*b by positivity)]
    have off : (4-s)*(a+b-branch 2 a b false s)-2*a*b =
        -Real.sqrt (4*a*b*(4-s-a)*(4-s-b)) := branch_offset a b false hs.2 ht
    have diff : a+b-branch 2 a b false s ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith only [off,rad]) (sub_pos.mpr (hs.2.trans_lt ht))
    linarith only [diff,ha.1,hb.1]
  have div : 0 ≤ 4*a*b/(4-s) :=
    div_nonneg (by positivity) (sub_pos.mpr (hs.2.trans_lt ht)).le
  linarith only [branch_sum pa pb ht ca cb hs.2,ha.2,hb.2,div,nn]

theorem band_iff (ha : a ∈ Icc (3/4:ℝ) 1) (hb : b ∈ Icc (3/4:ℝ) 1)
    (hs : s ∈ Icc (1:ℝ) 2) (actual equal : Bool) :
    branch 2 a b actual s ∈ Icc (lo equal : ℝ) (hi equal : ℝ) ↔ actual = equal := by
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := gap ha hb hs
  cases actual <;> cases equal <;> norm_num [lo,hi,mem_Icc] <;>
    (first | constructor | intro) <;> linarith

variable {J : Type}

/-- Distinct rational choices prevent tip collisions without selecting
any orientations in advance. -/
structure Labels (k : J → ℚ) : Prop where
  distinct : Function.Injective k
  bounds : ∀ x, k x ∈ Icc (3/4:ℚ) 1

def label (index : J → ℕ) (x : J) : ℚ := 1-1/(4*((index x:ℚ)+1))

theorem labels_of_index {index : J → ℕ} (inj : Function.Injective index) :
    Labels (label index) := by
  constructor
  · intro i j eq
    unfold label at eq
    rw [sub_right_inj,one_div,one_div,inv_inj] at eq
    apply inj
    exact_mod_cast (show (index i:ℚ) = index j by linarith only [eq])
  intro x
  have h : 4 ≤ 4*((index x:ℚ)+1) := by linarith only [Nat.cast_nonneg (α := ℚ) (index x)]
  have small := div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 1)
    (by norm_num : (0:ℚ) < 4) h
  unfold label
  exact ⟨by linarith only [small],sub_le_self _ (by positivity)⟩

theorem labels_exist (J : Type) [Finite J] : ∃ k : J → ℚ, Labels k := by
  letI := Fintype.ofFinite J
  let e := Fintype.equivFin J
  exact ⟨_,labels_of_index (Fin.val_injective.comp e.injective)⟩

theorem Labels.real {k : J → ℚ} (code : Labels k) (x : J) :
    (k x : ℝ) ∈ Icc (3/4:ℝ) 1 := by
  have lower := (Rat.cast_le (K := ℝ)).mpr (code.bounds x).1
  push_cast at lower
  exact ⟨lower,by exact_mod_cast (code.bounds x).2⟩

theorem Labels.pos {k : J → ℚ} (code : Labels k) (x : J) : (0:ℝ) < k x := by
  linarith only [(code.real x).1]

assert_kernel_only gap
assert_kernel_only band_iff
assert_kernel_only labels_of_index
assert_kernel_only labels_exist

end TetraStereo.Combinatorics.Universal.Flip.Fan.Encoding
