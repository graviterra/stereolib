import TetraStereo.Combinatorics.UniversalRingNetworkQuinolGraph
import TetraStereo.Combinatorics.UniversalRingNetworkFamily

/-!
# A two-torsion model of hydroquinone with all fourteen atoms

Coordinates in hundredths of an angstrom. The regular aromatic ring,
radial substituents and chosen lengths constitute an idealized model.
Both hydroxyl H atoms have independent positions on a circle. The
distance to the attached carbon fixes each C-O-H angle.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Quinol
open HexagonStrip Filter Topology Set
open Universal.Choice.Orbit Equiv Recover Flex Role
noncomputable section

abbrev Arm := Bool → ℝ

def signZ (b : Bool) : ℤ := if b then 1 else -1

def along : Role → ℤ
  | ipso => 140
  | oxy => 279
  | tail => 311
  | flank _ => 70
  | ringH _ => 124

def across : Role → ℤ
  | flank y => signZ y * 70
  | ringH y => signZ y * 124
  | _ => 0

def axis (i : Site) : ℤ := signZ i.1 * along i.2

def offset (f : Arm) (i : Site) : ℝ := if i.2 = tail then f i.1 else 0

def pose (y z : Arm) (i : Site) : V :=
  !₂[(axis i : ℝ),(across i.2 : ℝ)*√3 + offset y i,offset z i]

def Circle (y z : Arm) := ∀ e, (y e)^2 + (z e)^2 = 8192

/-- Symmetric reference used to specify the constitutional action. -/
def refPose := pose (fun _ => 0) (fun _ => 64 * √2)

theorem ref_circle : Circle (fun _ => 0) (fun _ => 64 * √2) := by
  intro e
  norm_num [mul_pow]

theorem sq3 (x y : V) :
    ‖x-y‖^2 = (x 0-y 0)^2 + (x 1-y 1)^2 + (x 2-y 2)^2 := by
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs,add_assoc]

theorem coord (y z : Arm) (i j : Site) :
    table (pose y z) (i,j) =
      ((axis i : ℝ) - axis j)^2 +
      ((across i.2 : ℝ)*√3 + offset y i - ((across j.2 : ℝ)*√3 + offset y j))^2 +
      (offset z i - offset z j)^2 := by
  simp only [table,pose,sq3]
  rfl

theorem pose_injective (y z : Arm) : Function.Injective (pose y z) := by
  have tag : ∀ i j : Site, axis i = axis j → i = j ∨
      (i.2 ≠ tail ∧ j.2 ≠ tail ∧ across i.2 ≠ across j.2) := by decide
  intro i j eq
  have a : (axis i : ℝ) = axis j := congrArg (fun x : V => x 0) eq
  rcases tag i j (by exact_mod_cast a) with same|⟨hi,hj,ne⟩
  · exact same
  have b := congrArg (fun x : V => x 1) eq
  change (across i.2 : ℝ)*√3 + offset y i = (across j.2 : ℝ)*√3 + offset y j at b
  simp only [offset,if_neg hi,if_neg hj,add_zero] at b
  have t := mul_right_cancel₀ (by positivity : (√3:ℝ) ≠ 0) b
  exact absurd (by exact_mod_cast t : across i.2 = across j.2) ne

variable {y z : Arm}

theorem lengths (h : Circle y z) (s : Bool) :
    table (pose y z) ((s,tail),(s,oxy)) = 9216 ∧
    table (pose y z) ((s,tail),(s,ipso)) = 37433 := by
  have t := h s
  cases s <;> norm_num [coord,axis,signZ,along,across,offset,show oxy ≠ tail by decide,show ipso ≠ tail by decide] <;> constructor <;>
    linarith only [t]

theorem fixed_scaffold {i : Site} (n : i.2 ≠ tail) :
    pose y z i = refPose i := by simp [refPose,pose,offset,n]

theorem locked (h : Circle y z) : Locked Bond refPose (pose y z) := by
  have on : ∀ i j : Site, Bond i j →
      (i.2 ≠ tail ∧ j.2 ≠ tail) ∨
      (i.2 = tail ∧ j = (i.1,oxy)) ∨ (j.2 = tail ∧ i = (j.1,oxy)) := by decide
  have ht (i : Site) (hi : i.2 = tail) :
      table (pose y z) (i,(i.1,oxy)) = table refPose (i,(i.1,oxy)) := by
    rcases i with ⟨s,l⟩
    change l = tail at hi
    subst l
    exact (lengths h s).1.trans (lengths ref_circle s).1.symm
  intro i j b
  rcases on i j b with ⟨i',j'⟩|⟨i',rfl⟩|⟨j',rfl⟩
  · simp only [table,fixed_scaffold i',fixed_scaffold j']
  · exact ht i i'
  simpa only [table,norm_sub_rev (pose y z j) (pose y z (j.1,oxy)),
    norm_sub_rev (refPose j) (refPose (j.1,oxy))] using ht j j'

assert_kernel_only ref_circle
assert_kernel_only sq3
assert_kernel_only coord
assert_kernel_only pose_injective
assert_kernel_only lengths
assert_kernel_only fixed_scaffold
assert_kernel_only locked

end
end TetraStereo.Combinatorics.RingBoundary.Network.Quinol
