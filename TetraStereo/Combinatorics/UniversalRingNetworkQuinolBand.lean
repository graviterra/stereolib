import TetraStereo.Combinatorics.UniversalRingNetworkQuinolPanel

/-!
# Closed angular sectors with nonempty interior permit more ambiguity than exact distances

An in-plane component of at least 0.50 Å on either side suffices,
with 0.20 Å independent error on each of the four lengths. Neither
coplanarity nor equal absolute heights are required.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Quinol
open HexagonStrip Filter Topology Set
open Universal.Choice.Orbit Equiv Recover Flex Role
noncomputable section

def spanSq (E : Table Site) (e b : Bool) := E ((e,tail),(e,ringH b))
def distances (E : Table Site) : Sample := fun e b => √(spanSq E e b)
def Follows (E : Table Site) (d : Sample) := ∀ e b, |d e b - distances E e b| ≤ 20
def Sector (y : Arm) (l r : Bool) :=
  ∀ e, if side l r e then 50 ≤ y e else y e ≤ -50

variable {y z : Arm} {l r : Bool} {d : Sample}

theorem span_formula (c : Circle y z) (e b : Bool) :
    spanSq (T y z) e b = 89289 - 248 * √3 * (if b then y e else -y e) := by
  unfold spanSq T
  have h := c e
  cases e <;> cases b <;>
    norm_num [coord,axis,along,across,offset,signZ,show ringH true ≠ tail by decide,
      show ringH false ≠ tail by decide] <;>
    linarith only [h,Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

private theorem in_range {t x : ℝ} (h : |x - √(89289 - 248 * √3 * t)| ≤ 20) :
    (50 ≤ t → short x = true) ∧ (t ≤ -50 → short x = false) := by
  have a : (3:ℝ)/2 < √3 := by
    apply (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 3/2)).mpr
    norm_num
  constructor
  · intro u
    have v : √(89289 - 248 * √3 * t) < 270 := by
      apply (Real.sqrt_lt' (by norm_num : (0:ℝ) < 270)).mpr
      nlinarith only [a,u]
    simp only [short,decide_eq_true_eq]
    linarith only [v,(abs_le.mp h).2]
  intro u
  have v : 310 < √(89289 - 248 * √3 * t) := by
    apply (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 310)).mpr
    nlinarith only [a,u]
  simp only [short,decide_eq_false_iff_not]
  linarith only [v,(abs_le.mp h).1]

theorem sector_record (c : Circle y z) (u : Sector y l r) (h : Follows (T y z) d) :
    record d = panel l r := by
  apply record_panel
  intro e b
  have w := h e b
  rw [distances,span_formula c] at w
  have f := in_range w
  have a := u e
  cases k : side l r e <;> cases b <;> simp [k] at a f ⊢ <;>
    first | exact f.1 (by linarith) | exact f.2 (by linarith)

theorem sector_separation (c : Circle y z) (u : Sector y l r)
    (a : (z false)^2 ≠ (z true)^2) (h : Follows (T y z) d) :
    OrdinaryIdentifies Bond refPose (shape (T y z)) ∧
    ¬ JointIdentifies Bond refPose (shape (record d)) := by
  exact ⟨(one_shape c).1.mpr a,panel_sharp.2.2.1 _ ⟨l,r,sector_record c u h⟩⟩

theorem sector_pair {y' z' : Arm} {d' : Sample} {l' r' : Bool}
    (c : Circle y z) (u : Sector y l r) (h : Follows (T y z) d) (a : l = r)
    (c' : Circle y' z') (u' : Sector y' l' r') (h' : Follows (T y' z') d') (a' : l' ≠ r')
    {g : Perm Site} (k : g ∈ K) (m : Marking Site) (hm : Marks Bond m) :
    common m (register (record d) (record d') g) ↔ Allowed m g := by
  rw [sector_record c u h,sector_record c' u' h']
  exact exchange_test ((panel_sides l r).1.mpr a) ((panel_sides l' r').2.mpr a') k m hm

assert_kernel_only span_formula
assert_kernel_only sector_record
assert_kernel_only sector_separation
assert_kernel_only sector_pair

end
end TetraStereo.Combinatorics.RingBoundary.Network.Quinol
