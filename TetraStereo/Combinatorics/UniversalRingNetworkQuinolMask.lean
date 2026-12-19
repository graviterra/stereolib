import TetraStereo.Combinatorics.UniversalRingNetworkQuinolTorsion

/-! # Exact symmetry tests at all pairs of hydroxyl torsions -/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Quinol
open HexagonStrip Filter Topology Set
open Universal.Choice.Orbit Equiv Recover Flex Role
noncomputable section

variable {y z : Arm}

theorem fixA (y z : Arm) : A ∈ mask (T y z) ↔ y = 0 := by
  change Preserved _ _ ↔ _
  rw [← relabel_iff,turnA]
  constructor
  · intro h
    have neg := recoverY h
    funext i
    have hi : -y i = y i := congrFun neg i
    change y i = 0
    linarith
  rintro rfl
  rw [neg_zero]

private theorem flip_heights (h : Circle y z) (eq : (y false)^2 = (y true)^2) :
    rev z = z ∨ rev z = -z := by
  have t : (z false)^2 = (z true)^2 := by linarith only [h false,h true,eq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp t with e|e
  · left
    funext i
    cases i <;> simp [rev,e]
  right
  funext i
  cases i <;> simp [rev,e]

theorem fixB (h : Circle y z) : B ∈ mask (T y z) ↔ y false = y true := by
  change Preserved _ _ ↔ _
  rw [← relabel_iff,turnB]
  constructor
  · exact fun e => congrFun (recoverY e) true
  intro eq
  have t : rev y = y := by funext i; cases i <;> simp [rev,eq]
  rw [t]
  rcases flip_heights h (by rw [eq]) with e|e
  · rw [e]
  rw [e,reflectZ]

theorem fixAB (h : Circle y z) : AB ∈ mask (T y z) ↔ y false = -y true := by
  change Preserved _ _ ↔ _
  rw [← relabel_iff,turnAB]
  constructor
  · exact fun e => (congrFun (recoverY e) false).symm
  intro eq
  have t : -rev y = y := by funext i; cases i <;> simp [rev,eq]
  rw [t]
  rcases flip_heights h (by rw [eq,neg_sq]) with e|e
  · rw [e]
  rw [e,reflectZ]

theorem pair_iff (h : Circle y z) :
    (B ∈ mask (T y z) ∨ AB ∈ mask (T y z)) ↔ (y false)^2 = (y true)^2 := by
  rw [fixB h,fixAB h,sq_eq_sq_iff_eq_or_eq_neg]

theorem height_iff (h : Circle y z) :
    (y false)^2 = (y true)^2 ↔ (z false)^2 = (z true)^2 := by
  constructor <;> intro e <;> linarith only [h false,h true,e]

/-- The two physically planar representatives. -/
def amp : ℝ := 64 * √2
def sameY (t : ℝ) : Arm := fun _ => t
def oppositeY (t : ℝ) : Arm := fun e => if e then t else -t
def cis : Table Site := T (sameY amp) 0
def trans : Table Site := T (oppositeY amp) 0

theorem amp_pos : 0 < amp := by unfold amp; positivity
theorem amp_sq : amp^2 = 8192 := by norm_num [amp,mul_pow]

theorem cis_circle : Circle (sameY amp) 0 := by
  intro e
  simp [sameY,amp_sq]

theorem trans_circle : Circle (oppositeY amp) 0 := by
  intro e
  cases e <;> simp [oppositeY,amp_sq]

theorem cis_mask : A ∉ mask cis ∧ B ∈ mask cis ∧ AB ∉ mask cis := by
  rw [cis,fixA,fixB cis_circle,fixAB cis_circle]
  refine ⟨fun h => amp_pos.ne' (congrFun h true),rfl,?_⟩
  change amp ≠ -amp
  linarith [amp_pos]

theorem trans_mask : A ∉ mask trans ∧ B ∉ mask trans ∧ AB ∈ mask trans := by
  rw [trans,fixA,fixB trans_circle,fixAB trans_circle]
  refine ⟨fun h => amp_pos.ne' (congrFun h true),?_,rfl⟩
  change -amp ≠ amp
  linarith [amp_pos]

assert_kernel_only fixA
assert_kernel_only fixB
assert_kernel_only fixAB
assert_kernel_only pair_iff
assert_kernel_only height_iff
assert_kernel_only amp_pos
assert_kernel_only amp_sq
assert_kernel_only cis_circle
assert_kernel_only trans_circle
assert_kernel_only cis_mask
assert_kernel_only trans_mask

end
end TetraStereo.Combinatorics.RingBoundary.Network.Quinol
