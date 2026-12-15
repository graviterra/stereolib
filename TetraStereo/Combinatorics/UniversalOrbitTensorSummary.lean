import TetraStereo.Combinatorics.UniversalOrbitTensorBranch
import TetraStereo.Combinatorics.UniversalOrbitTensorReject

/-!
# Contractible branches whose exact cover cost depends on the endpoints

Both tests use normalized spatial coordinates in the same negative-hand
branch. Every placement passes the spacing and angle checks in Spatial.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut.Pentagon
open Set Cardinal Hinge Mirror UniversalStereo
noncomputable section

def Describes (J : Set ℝ) (S : Input → ℝ → Prop) :=
  ContractibleSpace ↥(branch J) ∧
  (∀ p ∈ branch J, (∃ k ∈ J, Spatial k (decode p)) ∧ hand p < 0 ∧ Chiral paired p) ∧
  ∀ i v, S i v ↔ frame (i.val,v) ∈ branch J

theorem geometric_transition {lo hi : ℚ} (lower : 1 ≤ lo) (gap : lo < hi) (upper : hi < 2)
    (K : Type) [Field K] :
    (Describes (Ioo (lo:ℝ) hi) (Strict lo hi) ∧ AtCapacity K (Strict lo hi) ∧
      Minimum (Strict lo hi) ℵ₀ ∧ Minimum (Reject (Strict lo hi)) 𝔠) ∧
    (Describes (Icc (lo:ℝ) hi) (ClosedTest lo hi) ∧ AtCapacity K (ClosedTest lo hi) ∧
      Minimum (ClosedTest lo hi) 𝔠 ∧ Minimum (Reject (ClosedTest lo hi)) ℵ₀) := by
  have h : Window lo hi := ⟨gap.le,lower.trans gap.le,upper⟩
  have le : (lo:ℝ) < hi := by exact_mod_cast gap
  have sub : Icc (lo:ℝ) hi ⊆ Ico (1:ℝ) 2 := fun _ x =>
    ⟨(by exact_mod_cast lower : 1 ≤ (lo:ℝ)).trans x.1,
      x.2.trans_lt (by exact_mod_cast upper : (hi:ℝ) < 2)⟩
  have openSub := Ioo_subset_Icc_self.trans sub
  have t := h.transition gap K
  have a := h.both_answers gap
  refine ⟨⟨⟨branch_contractible openSub (convex_Ioo ..) (nonempty_Ioo.mpr le),
    fun _ => branch_spec openSub,fun i v => (branch_iff i v).symm⟩,t.1.1,a.1⟩,
    ⟨branch_contractible sub (convex_Icc ..) (nonempty_Icc.mpr le.le),
      fun _ => branch_spec sub,?_⟩,t.2.1,a.2⟩
  intro i v
  simp only [ClosedTest,relation,future_iff,atValue,true_implies,branch_iff]

assert_kernel_only geometric_transition
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut.Pentagon
