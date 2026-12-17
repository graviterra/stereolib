import TetraStereo.Combinatorics.FourLawQCenter

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Fold
open Select
open scoped Classical
variable [Fact p.Prime] {x y : ZMod p → Bool} {k : ℕ}

theorem recenter (x : ZMod p → Bool) (d : Dir p) (c : ZMod p) (L : List (ZMod p)) :
    read L d x = trans L (step c d x) := by
  change trans L (step 0 d x) = _
  rw [← roll L (c*(d⁻¹).val) (step 0 d x)]
  apply congrArg (trans L)
  funext i
  change x (0 + (c * (d⁻¹).val + i * 1) * d.val) = x (c+i*d.val)
  rw [zero_add,mul_one,add_mul,mul_assoc,Units.inv_mul,mul_one]

theorem row_of_center (hp : Odd p) (hq : ((p-1)/2).Prime) (large : 7 ≤ p)
    (cen : Centered x) (d : Dir p) (L : List (ZMod p)) :
    Mirror.row x d L = Mirror.row x 1 L := by
  obtain ⟨c,hc⟩ := cen
  have scale (j : ℕ) (i : ZMod p) : x (c+i*4^j) = x (c+i) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,← mul_assoc,hc,ih]
  have one (a : Dir p) (j : ℕ) (ha : (4:ZMod p)^j = a.val) :
      Mirror.row x a L = Mirror.row x 1 L := by
    have e : step c a x = step c 1 x := by
      funext i;simpa only [step,← ha,mul_one] using scale j i
    have f : step c (-a) x = step c (-1) x := by
      funext i
      simpa only [step,Units.val_neg,← ha,mul_neg,neg_mul,mul_one] using scale j (-i)
    unfold Mirror.row
    rw [recenter x a c,recenter x (-a) c,recenter x 1 c,recenter x (-1) c,Units.val_neg,Units.val_neg,e,f]
    rfl
  obtain ⟨j,hj|hj⟩ := generate_four hp hq large d
  · exact one d j hj
  have e := one (-d) j hj
  rwa [Mirror.row,neg_neg,add_comm] at e

/-- Failure of the two-step selector is exactly one centered symmetry. -/
theorem failure_iff_center (hq : ((p-1)/2).Prime) (large : 7 ≤ p) :
    ¬ Selectable x ↔ ∃ c : ZMod p, ∀ i, x (c+i*4) = x (c+i) := by
  have hp := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  rw [safe_failure hp hq]
  refine ⟨center_of_flat hp hq,fun h d => ?_⟩
  have e := row_of_center hp hq large h d [0,1]
  simp only [Mirror.row,reflect_pair] at e
  linarith

assert_kernel_only failure_iff_center
#print axioms failure_iff_center

end Fold
end Spectral

end Law

end
end TetraStereo.Four
