import TetraStereo.Combinatorics.UniversalRingNetworkQuinolGeometry

/-!
# The projected OH coordinates govern every match

For arbitrary independent rotations, two labelled distance tables are
equal exactly when the in-plane transverse coordinates agree and the
two heights agree up to one global sign. No projected angle is inferred
from a single bond length.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Quinol
open HexagonStrip Filter Topology Set
open Universal.Choice.Orbit Equiv Recover Flex Role
noncomputable section

def rev (f : Arm) : Arm := fun s => f (!s)
def T (y z : Arm) := table (pose y z)

theorem turnA (y z : Arm) : relabel A (T y z) = T (-y) z := by
  have a : ∀ i : Site, axis (A i) = axis i ∧ across (A i).2 = -across i.2 ∧
      ((A i).2 = tail ↔ i.2 = tail) := by decide
  have fy (i : Site) : offset y (A i) = -offset (-y) i := by
    unfold offset
    simp only [(a i).2.2,show (A i).1 = i.1 from rfl,Pi.neg_apply]
    split <;> simp
  have fz (i : Site) : offset z (A i) = offset z i := by
    simp only [offset,(a i).2.2,show (A i).1 = i.1 from rfl]
  funext ⟨i,j⟩
  change table (pose y z) (A i,A j) = table (pose (-y) z) (i,j)
  rw [coord,coord,(a i).1,(a j).1,(a i).2.1,(a j).2.1,fy,fy,fz,fz]
  push_cast
  ring

theorem turnB (y z : Arm) : relabel B (T y z) = T (rev y) (rev z) := by
  have b : ∀ i : Site, axis (B i) = -axis i := by decide
  funext ⟨i,j⟩
  change table (pose y z) (B i,B j) = table (pose (rev y) (rev z)) (i,j)
  rw [coord,coord,b i,b j,Int.cast_neg,Int.cast_neg]
  rw [show (-(axis i : ℝ) - -(axis j : ℝ))^2 = ((axis i : ℝ)-axis j)^2 by ring]
  rfl

theorem turnAB (y z : Arm) : relabel AB (T y z) = T (-rev y) (rev z) := by
  rw [AB,← relabel_mul,turnA,turnB]
  rfl

theorem reflectZ (y z : Arm) : T y (-z) = T y z := by
  have h (i : Site) : offset (-z) i = -offset z i := by
    simp only [offset,Pi.neg_apply]
    split <;> simp
  funext ⟨i,j⟩
  unfold T
  rw [coord,coord,h,h]
  ring

theorem transverse (y z : Arm) (s : Bool) :
    T y z ((s,tail),(s,flank false)) - T y z ((s,tail),(s,flank true)) =
      280 * √3 * y s := by
  unfold T
  norm_num [coord,axis,along,across,offset,signZ,show flank true ≠ tail by decide,show flank false ≠ tail by decide]
  ring

theorem recoverY {y z y' z' : Arm} (eq : T y z = T y' z') : y = y' := by
  funext s
  have a := transverse y z s
  rw [eq,transverse] at a
  exact mul_left_cancel₀ (by positivity : (280:ℝ) * √3 ≠ 0) a.symm

theorem recoverZ {y z z' : Arm} (h : Circle y z) (h' : Circle y z')
    (eq : T y z = T y z') : z = z' ∨ z = -z' := by
  have q (s : Bool) : (z s)^2 = (z' s)^2 := by linarith only [h s,h' s]
  have e := congrFun eq ((false,tail),(true,tail))
  unfold T at e
  simp only [coord,offset,if_true,add_right_inj] at e
  have prod : z false * z true = z' false * z' true := by
    linarith only [e,q false,q true]
  have signs (s : Bool) := sq_eq_sq_iff_eq_or_eq_neg.mp (q s)
  rcases signs false with n|n <;> rcases signs true with t|t
  · exact .inl (funext fun b => by cases b <;> assumption)
  · rw [n,t] at prod
    rcases mul_eq_zero.mp (show z' false * z' true = 0 by linarith only [prod]) with u|v
    · exact .inr (funext fun b => by cases b <;> simp [n,t,u])
    exact .inl (funext fun b => by cases b <;> simp [n,t,v])
  · rw [n,t] at prod
    rcases mul_eq_zero.mp (show z' false * z' true = 0 by linarith only [prod]) with u|v
    · exact .inl (funext fun b => by cases b <;> simp [n,t,u])
    exact .inr (funext fun b => by cases b <;> simp [n,t,v])
  exact .inr (funext fun b => by cases b <;> simp [n,t])

theorem table_iff {y z y' z' : Arm} (h : Circle y z) (h' : Circle y' z') :
    T y z = T y' z' ↔ y = y' ∧ (z = z' ∨ z = -z') := by
  constructor
  · intro eq
    obtain rfl := recoverY eq
    exact ⟨rfl,recoverZ h h' eq⟩
  rintro ⟨rfl,rfl|rfl⟩
  · rfl
  exact reflectZ _ _

assert_kernel_only turnA
assert_kernel_only turnB
assert_kernel_only turnAB
assert_kernel_only reflectZ
assert_kernel_only transverse
assert_kernel_only recoverY
assert_kernel_only recoverZ
assert_kernel_only table_iff

end
end TetraStereo.Combinatorics.RingBoundary.Network.Quinol
