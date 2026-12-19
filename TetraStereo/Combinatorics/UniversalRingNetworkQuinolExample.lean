import TetraStereo.Combinatorics.UniversalRingNetworkQuinolPersistence

/-!
# Two explicit nonplanar pairs with all fourteen lengths and twenty angles fixed

At one end the in-plane and normal components are both 0.64 Å.
If both ends tilt by 45°, the full-table ambiguity survives.
If only one end tilts, the ambiguity survives on contact panels only.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Quinol
open HexagonStrip Filter Topology Set
open Universal.Choice.Orbit Equiv Recover Flex Role
noncomputable section

theorem angle_inventory :
    (Finset.univ.filter (fun t : Site × Site × Site =>
      Bond t.1 t.2.1 ∧ Bond t.2.1 t.2.2 ∧ t.1 ≠ t.2.2)).card = 2 * 20 := by decide

/-- The first argument chooses whether both OH groups tilt. The second
selects the side of the left OH hydrogen. -/
def demoY (both left : Bool) : Arm :=
  fun i => if i then 64 else if left then (if both then 64 else amp)
    else -(if both then 64 else amp)

def demoZ (both : Bool) : Arm := fun i => if i || both then 64 else 0
def demo (both left : Bool) := pose (demoY both left) (demoZ both)

theorem demo_circle (j k : Bool) : Circle (demoY j k) (demoZ j) := by
  intro e
  cases j <;> cases k <;> cases e <;> norm_num [demoY,demoZ,amp_sq]

theorem demo_valid (j k : Bool) : InternalCoordinates (demo j k) ∧
    Function.Injective (demo j k) ∧ ¬ Coplanar (demo j k) := by
  refine ⟨internal_iff.mpr (local_geometry (demo_circle j k)),pose_injective _ _,?_⟩
  rw [demo,coplanar_pose]
  intro eq
  have w := congrFun eq true
  norm_num [demoZ] at w

theorem demo_sector (j k : Bool) : Sector (demoY j k) k true := by
  intro e
  have u : 50 ≤ amp := by nlinarith only [amp_pos,amp_sq]
  cases j <;> cases k <;> cases e <;> norm_num [side,demoY] <;> linarith

theorem demo_probe (j k : Bool) {d : Sample} (h : Follows (table (demo j k)) d) :
    record d = panel k true :=
  sector_record (demo_circle j k) (demo_sector j k) h

theorem balanced_demo :
    SameSide (table (demo true true)) ∧ Opposite (table (demo true false)) := by
  have a := demo_circle true true
  have b := demo_circle true false
  change SameSide (T (demoY true true) (demoZ true)) ∧ Opposite (T (demoY true false) (demoZ true))
  rw [SameSide,Opposite,fixB a,fixAB a,fixAB b,fixB b]
  norm_num [demoY]

theorem balanced_pair {g : Perm Site} (k : g ∈ K) (m : Marking Site) (hm : Marks Bond m) :
    common m (register (table (demo true true)) (table (demo true false)) g) ↔ Allowed m g :=
  exchange_test balanced_demo.1 balanced_demo.2 k m hm

theorem demo_full (j k : Bool) :
    (OrdinaryIdentifies Bond refPose (shape (table (demo j k))) ↔ j = false) ∧
    (JointIdentifies Bond refPose (shape (table (demo j k))) ↔ j = false) := by
  have w : (demoZ j false)^2 ≠ (demoZ j true)^2 ↔ j = false := by
    cases j <;> norm_num [demoZ]
  exact ⟨(one_shape (demo_circle j k)).1.trans w,(one_shape (demo_circle j k)).2.trans w⟩

theorem demo_contacts (j : Bool) {d e : Sample}
    (a : Follows (table (demo j true)) d) (b : Follows (table (demo j false)) e) :
    ¬ JointIdentifies Bond refPose (shape (record d)) ∧
    ¬ JointIdentifies Bond refPose (shape (record e)) ∧
    ∀ g ∈ K, ∀ m, Marks Bond m →
      (common m (register (record d) (record e) g) ↔ Allowed m g) := by
  rw [demo_probe j true a,demo_probe j false b]
  exact ⟨panel_sharp.2.2.1 _ ⟨true,true,rfl⟩,panel_sharp.2.2.1 _ ⟨false,true,rfl⟩,
    fun _ k => exchange_test ((panel_sides _ _).1.mpr rfl)
      ((panel_sides _ _).2.mpr (by decide)) k⟩

assert_kernel_only angle_inventory
assert_kernel_only demo_circle
assert_kernel_only demo_valid
assert_kernel_only demo_sector
assert_kernel_only demo_probe
assert_kernel_only balanced_demo
assert_kernel_only balanced_pair
assert_kernel_only demo_full
assert_kernel_only demo_contacts

end
end TetraStereo.Combinatorics.RingBoundary.Network.Quinol
