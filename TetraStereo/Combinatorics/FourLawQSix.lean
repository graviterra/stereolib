import TetraStereo.Combinatorics.FourLawQTransfer

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Select
variable {n : ℕ} [NeZero n] {x y : ZMod n → Bool}

variable [Fact p.Prime] {v w : ZMod p → Bool}

theorem aligned_six (hp : Odd p) (t : Tie6 v w) (s : Selectable v) : v ∈ views w := by
  have hn : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    obtain ⟨r,hr⟩ := hp;omega
  obtain ⟨c,b,a,d,h⟩ := s
  obtain rfl : d = -a := pin hn h (reflect_selector _ _ _ _)
  have cost := low_cost c b
  obtain ⟨e,g,r⟩ := transfer_six hn t cost (reflect_selector c b w) h
  obtain rfl : g = -e := pin hn r (reflect_selector _ _ _ _)
  refine Mirror.one_row hp (a := a) (b := e) (fun L hl => ?_)
  have z := six_sum t (cost.mul (at_offsets L hl)) (by decide)
  rw [picked_sum h (fun i => read L i v),picked_sum r (fun i => read L i w)] at z
  exact z

/-- Six positions suffice against every rival if the reference has
a pair-correlation selector. -/
theorem prime_six (hp : Odd p) (v w : ZMod p → Bool) (s : Selectable v) :
    parityCounts 6 v = parityCounts 6 w ↔ v ∈ views w := by
  rw [one_arity (by decide) (by decide)]
  refine ⟨fun eq => ?_,fun h => view_eq h 6⟩
  rcases wt_layer (project_scans (by decide : 2 ≤ 6) eq.symm) with h|h
  · exact aligned_six hp ⟨h,no_tie hp _,eq⟩ s
  have fy : flip w ∈ views w := by
    apply has_view.mpr
    refine ⟨0,1,Or.inr ?_⟩
    funext i;simp [flip,step]
  have e := aligned_six hp (w := flip w) ⟨h,no_tie hp _,eq.trans (view_eq fy 6).symm⟩ s
  exact (cutoff (n := p) (k := orderAt p)).mp le_rfl v w
    ((view_eq e _).trans (view_eq fy _))

theorem identify_31 (y : ZMod 31 → Bool) :
    parityCounts 6 Example31.word = parityCounts 6 y ↔ Example31.word ∈ views y := by
  haveI : Fact (Nat.Prime 31) := ⟨by decide⟩
  exact prime_six (by decide) _ y Example31.selects

assert_kernel_only prime_six
assert_kernel_only identify_31
#print axioms prime_six

end Select
end Spectral

end Law

end
end TetraStereo.Four
