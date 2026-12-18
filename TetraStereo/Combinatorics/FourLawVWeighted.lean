import TetraStereo.Combinatorics.FourLawVLoss

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Anchor
open Select
open scoped Classical
variable {n k : ℕ} [NeZero n] {x y : ZMod n → Bool} {f : Scalar n}

def margin (b : ZMod n → Bool) (f : Scalar n) (z : ZMod n → Bool) :=
  (f z)^2 * (1 - missing b z)

def Wins (x : ZMod n → Bool) : Prop :=
  ∃ b ∈ blocks x, ∃ f : Scalar n, Order raw 2 f ∧ 0 < ∑ z ∈ blocks x, margin b f z

theorem lifted (t : Tie6 x y) (g : Scalar n) (o : Order raw 5 g)
    (pos : 0 < ∑ z ∈ blocks x, g z) : 0 < ∑ z ∈ blocks y, g z := by
  have eq := total_eq t ((Order.point 0).mul o)
  rw [rooted,rooted] at eq
  have h := mul_pos (multiplicity x) pos
  rw [eq] at h
  exact pos_of_mul_pos_right h (multiplicity y).le

theorem score_cost (b : ZMod n → Bool) (h : Order raw 2 f) :
    Order raw 5 (margin b f) := by
  exact (show Order raw 5 (fun z => f z ^ 2 * (1-missing b z)) by
    simp only [sq]
    exact (h.mul h).mul (((Order.const _).raise (by decide)).sub (missing_cost b)))

theorem recover (t : Tie6 x y) (w : Wins x) : x ∈ views y := by
  obtain ⟨b,hb,f,o,pos⟩ := w
  have p := lifted t _ (score_cost b o) pos
  by_contra neg
  apply p.not_ge
  refine sum_nonpos (fun z hz => mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ?_)
  apply sub_nonpos.mpr
  exact apart ((block_wt hb).trans (t.same.trans (block_wt hz).symm))
    (by rintro rfl;exact neg (common (block_view hb) (block_view hz)))

/-- A single quadratic test on the rooted views certifies the entire record. -/
theorem six (odd : Odd n) (w : Wins x) (y : ZMod n → Bool) :
    parityCounts 6 x = parityCounts 6 y ↔ x ∈ views y := by
  rw [one_arity (by decide) (by decide)]
  refine ⟨fun eq => ?_,fun h => view_eq h 6⟩
  rcases wt_layer (project_scans (by decide : 2 ≤ 6) eq.symm) with h|h
  · exact recover ⟨h,no_tie odd _,eq⟩ w
  have fy : flip y ∈ views y := by
    apply has_view.mpr
    refine ⟨0,1,Or.inr ?_⟩
    funext i;simp [flip,step]
  have e := recover (y := flip y) ⟨h,no_tie odd _,eq.trans (view_eq fy 6).symm⟩ w
  exact (cutoff (n := n) (k := orderAt n)).mp le_rfl x y
    ((view_eq e _).trans (view_eq fy _))

assert_kernel_only six

end Anchor
end Spectral

end Law

end
end TetraStereo.Four
