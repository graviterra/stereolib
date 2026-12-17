import TetraStereo.Combinatorics.FourLawQOrbitTest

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

/-- A failure of the order-six bound occurs exactly when the following
restricted class contains a witness to incompatible phase equations. -/
theorem six_boundary :
    6 < orderAt p ↔ 17 ≤ p ∧ ¬ ((p-1)/2).Prime ∧
      ∃ v w : ZMod p → Bool, Tie6 v w ∧ (∃ s, Blind v s) ∧
        (∀ s, Blind v s ↔ Blind w s) ∧
        ∀ C : Finset (Demand v), Covers C → ∃ T : Finset (Demand v),
          T ⊆ C ∧ T.card ≤ 2 ∧ ∀ a : Steps p, ∃ s ∈ T, s.val a ≠ request v w s := by
  have prime := (Fact.out : p.Prime)
  constructor
  · intro high
    have big : 14 ≤ p := by
      by_contra! small
      exact high.not_ge (cutoff.mpr (minority_bound (by decide) (by decide) small))
    have large : 17 ≤ p := by
      by_contra! small
      interval_cases p <;> revert prime <;> decide
    have hp := prime.odd_of_ne_two (by omega)
    have ex : ¬ Resolves p 6 := fun h => high.not_ge (cutoff.mpr h)
    unfold Resolves at ex
    push Not at ex
    obtain ⟨v,w,eq,bad⟩ := ex
    have aligned : ∃ w, Tie6 v w ∧ v ∉ views w := by
      rcases wt_layer (project_scans (by decide : 2 ≤ 6) eq.symm) with h|h
      · exact ⟨w,⟨h,no_tie hp _,eq⟩,bad⟩
      have fy : flip w ∈ views w := by
        apply has_view.mpr
        refine ⟨0,1,Or.inr ?_⟩
        funext i;simp [flip,step]
      refine ⟨flip w,⟨h,no_tie hp _,eq.trans (view_eq fy _).symm⟩,fun e => bad ?_⟩
      exact (cutoff (n := p) (k := orderAt p)).mp le_rfl v w
        ((view_eq e _).trans (view_eq fy _))
    obtain ⟨z,t,hz⟩ := aligned
    have miss : ¬ Selectable v := fun sel => hz (aligned_six hp t sel)
    refine ⟨large,fun hq => high.not_ge (safe_six hq),v,z,t,
      ((obstruction v).mp miss).resolve_left (by omega),common_blind t,?_⟩
    intro C cov
    have fail := mt (two_requests hp t C cov).mpr hz
    unfold Compatible at fail
    push Not at fail
    exact fail
  rintro ⟨large,_,v,w,t,_,_,fail⟩
  have hp := prime.odd_of_ne_two (by omega)
  by_contra! low
  obtain ⟨T,sub,sz,bad⟩ := fail univ full_cover
  obtain ⟨a,ha⟩ := (two_requests hp t _ full_cover).mp (cutoff.mp low v w t.eq) T sub sz
  obtain ⟨s,hs,h⟩ := bad a
  exact h (ha s hs)

assert_kernel_only six_boundary
#print axioms six_boundary

end Fold
end Spectral

end Law

end
end TetraStereo.Four
